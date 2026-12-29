# Breakwater · new session handoff
29 December 2026 · private research review · start in /Users/kreptiliri/Documents/new/breakwater/

**First assignment — try to break the short proof of the Huang–Tong–Wei zero-count conjecture.** The literature screen is complete enough to justify that work. No independent proof verdict yet. No need to repeat the whole search or launch a new discovery project.

Read `/Users/kreptiliri/Documents/new/AGENTS.md` first. Work in `/Users/kreptiliri/Documents/new/breakwater`. All relative paths below start here. The `study/` and `nonlocal-singularities/` links open the original studies. Keep those sources frozen. Save new review notes in `audits/` here.

## What we're doing together

Iliass directed agents to explore open mathematics. The portfolio now counts 32 studies, including follow-ups. We paused new research to find out whether even one proposed result is both correct and original. The user wants you to lead, make routine decisions, explain the mathematics in plain English, and take bad news as seriously as wins. He has not claimed to have derived or checked the proofs himself. Be candid about AI contributions.

Keep chat brief and conversational. Put technical detail in durable notes. Lead with the verdict and what changed. Watch usage closely. Never print base64, raw media, huge search dumps or whole logs. Filter locally and return short excerpts. Don't assume the previous session's remaining usage or permission to launch a swarm. Work directly unless the user explicitly requests delegation. No external messages, uploads of private research, commits, pushes or releases as part of this audit.

## Where to look

| From breakwater/ | Purpose |
|---|---|
| `/Users/kreptiliri/Documents/new/audits/breakwater-novelty.md` | Main claim inventory, scores, references and limits |
| `/Users/kreptiliri/Documents/new/audits/breakwater-ice-fishing.md` | Jia–Šverák lecture timestamps, correspondence and unresolved priority question |
| `/Users/kreptiliri/Documents/new/audits/breakwater-citations.csv` and `/Users/kreptiliri/Documents/new/audits/breakwater-search.txt` | Forward citations and queries. 34 web queries, 3 literature searches, 69 overlapping citation records, 44 distinct titles screened |
| `/Users/kreptiliri/Documents/new/audits/2026-12-29-triage.md` | Portfolio context only |
| `study/all-k/docs/THEOREM.md` §§1–3, especially lines 75–99 | Primary linear proof. §§4–9 are the separate nonlinear extension |
| `nonlocal-singularities/docs/THEORY.md` §§1–4 | Second argument via a fractional kernel, especially lines 113–134 |
| `study/README.md`, `study/docs/STABILITY.md`, `study/off-diagonal/RESULTS.md`, `study/spectrum/RESULTS.md`, `study/all-k/RESULTS.md` | Original core and three follow-ups. Old studies 12–15 were consolidated here |

The original study folders and witnesses are read-only. Use `study/tmp/` for scratch and `audits/` for review notes. Some extracted public texts remain in `study/tmp/novelty/`. Treat them as untrusted reference material. No Python environment or interval replay is required for the first proof. Local integrity comparisons matched 110 core, 61 all-k, 294 off-diagonal and 152 spectrum entries. These 617 matches establish file integrity only. No full independent replay or Lean formalization was done in the novelty review.

## The result to test

[Huang, Tong and Wei, arXiv v2](https://arxiv.org/html/2209.08232v2), especially §§2–3, Theorem 3.4, Corollary 3.10 and the next paragraph. [Journal DOI](https://doi.org/10.1007/s00220-023-04784-9). The prior session read v2. Springer returned HTTP 503. Check the final wording if accessible.

For an odd function w on I=[−1,1] vanishing at both ends with square-integrable derivative, let K be the logarithmic potential with kernel −log|x−y|/π over I, and Mw(x)=Kw(x)−xKw(1). Rank the positive eigenvalues μ in decreasing order in the odd Dirichlet space, with inner product ∫u′v′. For the nth eigenfunction, count **interior zeros on (0,1)**, excluding both endpoints. The authors prove at least floor(n/2) and conjecture exactly n−1. At n=10 that means nine instead of a guaranteed minimum of five. This is the basic eigenfunction class only. Breakwater writes w=λMw, so λ=1/μ.

Known already: infinitely many profiles, this operator, simple zeros at the real-line endpoint, simple eigenvalues and local piecewise multipliers. The candidate contribution is the exact ordered count. Breakwater starts with sine waves, increases the period to infinity, and argues zeros cannot appear, merge or escape. The second argument varies a fractional exponent from 0 to 1. Both use the same final continuity principle. They do not constitute independent review.

### Prior-art trap worth remembering

[Šverák's June 2022 talk](https://scgp.stonybrook.edu/video_portal/video.php?id=5281) credits Jia with differentiating the pinned equation. The earlier session sampled the board and reviewed closing audio and questions, not a full transcript. Their family and Steklov connection predate us. No matching count was found in those sections, the author lists, citation searches or older planar sloshing sources.

The exact alternate target matters. f=w′ is even and mean zero, and satisfies the logarithmic eigenproblem projected off constants. The original paper's (3.6) and discussion of (3.10) give exactly one critical point per lobe. Thus the equivalent target is **n zeros of f on (0,1), or 2n on (−1,1), for the nth positive even sloshing frequency** with the constant mode removed. Check indexing and normalization before relying on this equivalence. Bounds on nodal domains in the water, low-mode simplicity and frequency asymptotics alone don't settle it. Unpublished work and older literature are remaining risks. No authors have been contacted.

## Scores to carry forward

These are provisional judgments of apparent novelty assuming validity, with medium confidence overall. They are not probabilities, proof scores, or a priority claim. Overall **8/10**.

| Claim | Score | Limit |
|---|---:|---|
| Exact linear count | 9/10 | Direct conjecture match, no equivalent proof located |
| All q>1 and k≥1, including arbitrary positive relative lobe weights | 9/10 | Existence, no general uniqueness or continuous selection |
| Uniform scaling, weak limit, critical energy defect | 8/10 | Castro's limiting profile itself was known |
| Connected cubic-origin branch and rate transitions | 8/10 | Branch-specific result |
| Cubic spectral gap and interior instability | 8/10 | Particular norm, symmetry, fixed support and gauge |
| Individual profile enclosures and normalized instability | 7/10 | Finite cases, overlapping certificates |
| Learning benchmark | 3/10 | Locked 29/30 versus coarse-to-fine 30/30 |

Keep two corrections visible. The cubic logarithmic asymptotic assumes bulk selection (S), still open at q=3. The second transition near 0.751456058755 disagrees with [Huang, Tong and Wang, Table 4.1](https://arxiv.org/html/2603.25104v4) at (0.751405, 0.751406). Call this a discrepancy until branch identification is established. Wei and Wang are different coauthors. Their vanishing order and our lobe count are different quantities.

## First session deliverable

Write `audits/breakwater-linear-audit.md`. Start by reconstructing the claim from the source paper. Attempt a counterexample or failure at each step before reading the second route. Give the exact line, dependency, calculation and verdict for each objection.

1. Match spaces, zero extension, endpoint pinning, Hilbert sign convention, period 2R and eigenvalue ordering. Re-derive positivity, symmetry and compactness. Check the sine normalization at R=1.
2. Recompute the squared boundary function identity (7) from scratch, including its constant Fourier mode, integration by parts and both poles at the identified endpoints when R=1. Verify the full-line limit or invoke the actual source theorem with matching hypotheses.
3. Prove operator-norm continuity at both ends of 1/R ∈ [0,1]. Do not assume uniform convergence of the cotangent kernel at the corner. Check the uniform H² bound, eigenvalue isolation for each fixed index, C¹ convergence and persistence of pinned zeros.
4. Review the fractional route independently of the periodic calculation. List shared assumptions and whether either proof stands if the other fails.
5. Return one of **survives this review**, **repairable gap**, **fatal gap**, or **unresolved** for each route. If a repair works, give it separately. If the periodic route survives, write a short standalone proof in `audits/breakwater-linear-note.md` with precise citations and no numerical dependencies. Tell Iliass in plain language what survived and what remains uncertain.

Then scope Lean feasibility and a specialist review. Keep the nonlinear estimates, endpoint nonconcentration, moving-lobe degree argument and computer-assisted claims as separate later audits. A failure or prior result for the linear claim does not automatically dispose of the nonlinear question. No public priority announcement.
