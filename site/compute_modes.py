#!/usr/bin/env python3
"""Regenerate modes.json with Python 3, NumPy and SciPy.

    uv run --no-project --with numpy --with scipy site/compute_modes.py

Collocate P K_t on even derivatives restricted to [0,1]. Product integration
resolves the logs against local Legendre polynomials. Integrate those same
polynomials to get w, so even the one-sided slopes use the original derivative.
"""

import json
from pathlib import Path

import numpy as np
from numpy.polynomial import legendre as leg
from scipy.linalg import eig
from scipy.optimize import brentq

RANKS = 6
ORDER = 24
# Sixteen panels, geometrically refined at the end of the support.
EDGES = np.r_[0, .25, .5, 1 - .25 * 4.0 ** -np.arange(13), 1]
X = np.linspace(0, 1, 65)
T = np.sin(np.linspace(0, np.pi / 2, 41)) ** 2


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


class Grid:
    def __init__(self, order):
        self.nodes, weights = leg.leggauss(order)
        self.h = np.diff(EDGES) / 2
        self.mid = EDGES[:-1] + self.h
        self.x = (self.mid[:, None] + self.h[:, None] * self.nodes).ravel()
        self.weights = (self.h[:, None] * weights).ravel()
        self.to_legendre = np.linalg.inv(leg.legvander(self.nodes, order - 1))
        self.line = self.log_weights(self.x) + self.log_weights(-self.x)

    def log_weights(self, targets):
        """Integrate log|target-y| on each panel, including nearby exterior poles."""
        # The usual Gauss rule suffices more than one panel width away.
        d = np.abs(targets[:, None] - self.x)
        matrix = np.log(np.where(d == 0, 1, d)) * self.weights
        # Split at the pole (or closest end). A sixth-power substitution
        # smooths the integrable singularity to O(r^5 log r) at r=0.
        u, weights = leg.leggauss(3 * len(self.nodes) + 16)
        r = (u + 1) / 2
        dr = 3 * weights * r**5
        for j, (mid, h) in enumerate(zip(self.mid, self.h)):
            rows = np.flatnonzero(abs(targets - mid) <= 3 * h)
            if not rows.size:
                continue
            pole = (targets[rows, None] - mid) / h
            start = np.clip(pole, -1, 1)
            moments = np.zeros((len(rows), len(self.nodes)))
            for end in (-1, 1):
                span = end - start
                offset = span * r**6
                # Compute distance before adding the tiny offset to start.
                dist = h * (abs(pole - start) + abs(offset))
                rule = h * abs(span) * dr * np.log(np.where(span == 0, 1, dist))
                basis = leg.legvander(start + offset, len(self.nodes) - 1)
                moments += np.einsum("ij,ijk->ik", rule, basis)
            block = slice(j * len(self.nodes), (j + 1) * len(self.nodes))
            matrix[rows, block] = moments @ self.to_legendre
        return matrix

    def operator(self, t):
        kernel = self.line.copy()
        if t:
            diff = self.x[:, None] - self.x
            total = self.x[:, None] + self.x
            # sinc(u) = sin(pi*u)/(pi*u). For the reflected term extract
            # log(1-u) at u=t*(x+y)/2, up to a constant annihilated by P.
            u = t * total / 2
            v = np.minimum(u, 1 - u)
            smooth = np.sinc(t * diff / 2) * np.sinc(v) / (1 - v)
            kernel += self.log_weights(2 / t - self.x)
            kernel += np.log(smooth) * self.weights
        return -(kernel - self.weights @ kernel) / np.pi

    def solve(self, t, samples=X):
        values, vectors = eig(self.operator(t))
        modes = []
        for n, i in enumerate(np.argsort(-values.real)[:RANKS], 1):
            check(values[i].imag == 0 and values[i].real > 0, f"bad eigenvalue at {t=}, {n=}")
            f = vectors[:, i].real.reshape(len(self.h), -1)
            modes.append(self.profile(n, values[i].real, f @ self.to_legendre.T, samples))
        return modes

    def profile(self, n, mu, coeffs, points):
        # Local antiderivatives, matched at panel boundaries.
        primitive = leg.legint(coeffs, lbnd=-1, axis=1) * self.h[:, None]
        areas = leg.legval(1, primitive.T)
        check(abs(areas.sum()) < 1e-12, "derivative has nonzero mean")
        primitive[:, 0] += np.r_[0, areas.cumsum()[:-1]]

        def evaluate(x, series):
            j = min(np.searchsorted(EDGES[1:], x), len(self.h) - 1)
            return leg.legval((x - self.mid[j]) / self.h[j], series[j])

        def w(x):
            return evaluate(x, primitive)

        def slope(x):
            return evaluate(x, coeffs)

        # Enumerate every critical point on each panel. On each resulting
        # monotone interval there can be at most one crossing.
        extrema = []
        for mid, h, c in zip(self.mid, self.h, coeffs):
            roots = leg.legroots(c)
            # At a shared edge both fits can round a root just outside.
            extrema.extend(mid + h * np.clip(z.real, -1, 1) for z in roots
                           if z.imag == 0 and abs(z) <= 1 + 1e-10)
        extrema.sort()
        heights = np.array([w(z) for z in extrema])
        check(np.all(abs(heights) > 1e-12), "flat zero")
        scale = np.sign(slope(0)) / max(abs(heights))
        zeros = [brentq(w, a, b, xtol=1e-15) for a, b in zip(extrema, extrema[1:])
                 if w(a) * w(b) < 0]
        slopes = np.array([slope(z) for z in [0, *zeros, 1]]) * scale
        check(len(zeros) == n - 1 and all(0 < z < 1 for z in zeros), f"wrong count at {n=}")
        check(slopes[0] > 0 and min(abs(slopes)) > 1e-8, f"bad slopes at {n=}")
        samples = np.array([w(x) for x in points]) * scale
        samples[[0, -1]] = 0
        return mu, np.array(zeros), slopes, samples


def main():
    grid = Grid(ORDER)
    coarse = Grid(ORDER // 2)
    reference_x = np.linspace(0, 1, 4097)
    periodic = grid.solve(1, reference_x)
    frames = [grid.solve(t) for t in T[:-1]]
    frames.append([(mu, z, d, w[::64]) for mu, z, d, w in periodic])
    print(f"t=0, N={len(coarse.x)} vs {len(grid.x)}          t=1, exact reference")
    print("n     delta mu       max delta z    delta w'(1)    error mu       max error w")
    for n, (lo, hi, sine) in enumerate(zip(coarse.solve(0), frames[0], periodic), 1):
        dm = abs(lo[0] - hi[0])
        dz = np.max(abs(lo[1] - hi[1]), initial=0)
        ds = abs(lo[2][-1] - hi[2][-1])
        em = abs(sine[0] - 1 / (n * np.pi))
        ew = max(abs(sine[3] - np.sin(n * np.pi * reference_x)))
        print(n, *(f"{v:14.7e}" for v in (dm, dz, ds, em, ew)))
        check(dm < 1e-7 and dz < 1e-7 and ds < 1e-5, f"refinement failed at {n=}")
        check(em < 1e-8 and ew < 1e-6, f"sine reference failed at {n=}")

    data = {
        "description": "Rows in increasing t. Modes ordered by rank n=1..6, odd, max |w|=1, w'(0)>0.",
        "samples": "w(j/64) = sin(n*pi*j/64) + residual[j-1]/10000 for j=1..63. w(0)=w(1)=0.",
        "slopes": "w' at 0, the listed interior zeros, and 1 (from inside).",
        "frames": [],
    }
    for t, modes in zip(T, frames):
        row = {"t": round(float(t), 10), "modes": []}
        for n, (mu, zeros, slopes, samples) in enumerate(modes, 1):
            residual = samples - np.sin(n * np.pi * X)
            row["modes"].append({
                "mu": round(float(mu), 11), "zeros": zeros.round(10).tolist(),
                "slopes": slopes.round(8).tolist(),
                "residual": np.rint(10000 * residual[1:-1]).astype(int).tolist(),
            })
        data["frames"].append(row)
    payload = (json.dumps(data, separators=(",", ":"), allow_nan=False) + "\n").encode()
    check(len(payload) < 120_000, f"data too large: {len(payload)} bytes")
    Path(__file__).with_name("modes.json").write_bytes(payload)
    print(f"{len(T) * RANKS} modes checked, modes.json: {len(payload)} bytes")


if __name__ == "__main__":
    main()
