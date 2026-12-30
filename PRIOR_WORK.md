# Prior work on pinned distances

All sources below were checked on **2026-12-30 UTC**. The search found
answers to the historical pair of questions allowing collinearities. It
found no complete resolution of the joint general-position and centered-cap
near-one question, or formalization subsuming this entire packet. These are
search findings. External proofs were not independently replayed.

## Which question?

[The catalogue](https://www.erdosproblems.com/654) asks about n points with
no four concyclic. [Erdős and Pach (1990), Problem 2(iii), p. 267](https://doi.org/10.1007/BF02122780)
also discuss the stronger assumptions used here. Both no three collinear
and the centered cap matter. The cap alone still permits the two-axis
construction. A fixed positive gap above one third leaves the near-one
question undecided.

* [Erdős Ledger](https://erdosledger.com/api/problems/654) lists partial
  status in the open group (2026-12-26). It distinguishes extremal growth,
  a negative near-one answer and a positive one-third gap. Its
  [bounds feed](https://erdosledger.com/api/problems/654/bounds) records
  Xiru An’s parity upper bound ⌈3n/4⌉−1 (2026-12-20). See Seijo below
  for a sharper reported asymptotic upper bound.
* [Erdős Problems AI](https://erdosproblems.ai/problems/654) says solved
  (answered, 2026-12-22). Its two answers refer to sets allowing
  collinearities. [Issue 12965](https://github.com/google-deepmind/formal-conjectures/issues/12965)
  (2026-12-30) flags a difference between catalogue and formal status.
* [Formal Conjectures at the checked main revision](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/654.lean)
  labels parts i and ii and the general-position one-third variant solved.
  It labels both `general_position_one_sub_eps` and `erdos_pach` open.
  [PR 11155](https://github.com/google-deepmind/formal-conjectures/pull/11155)
  merged on 2026-12-29. The file matches the
  [release pin](https://github.com/google-deepmind/formal-conjectures/blob/b42a5b46ac502db3ae1d58bfa2e1fb0558ec12f1/FormalConjectures/ErdosProblems/654.lean)
  byte for byte (Git blob `dfa6010e45b33492fd81d609a5e4111b91d74b85`).
  [The extraction script](scripts/upstream.py) also checks the plane,
  metric and triplewise definitions from that revision.

## Constructions and proofs

* [Feng et al., §3.1](https://arxiv.org/abs/2601.22401v1) (2026-01-29)
  report Aletheia’s two-axis configuration for n = 4m, m ≥ 10. Every
  pin has fewer than 3m distances. [Palomar search](https://data.palomar-registry.org/api/v1/results?q=erdos%20654)
  returned three records. The first two are the negative-answer
  formalizations by [Daniel Veljjanoski](https://data.palomar-registry.org/entries/PALOMAR-2026-11-02-000006-v1.json)
  (2026-11-02) and [ukniusanqian-alt](https://data.palomar-registry.org/entries/PALOMAR-2026-11-03-000009-v1.json)
  (2026-11-03). See also [AItoBit](https://github.com/AItoBit/erdos-654-lean).
* The [Solved Conjectures argument](https://github.com/1337isnot1337/solved-conjectures/pull/968)
  credited to WadeDavis with Codex gives a mean gap above one third,
  allowing arbitrary collinearities (tracker date 2026-11-27).
  See [the Lean statement](https://github.com/1337isnot1337/solved-conjectures/blob/3456562bf6997ea7fb9ecf439e1670c872ece665/lean/Conjectures/ErdosPinnedDistanceTheorem.lean).
  [Raditya Muhyidin Wijaya](https://zenodo.org/records/25177758)
  (2026-12-14) treats the one-third question in general position.
  [Xiru An](https://zenodo.org/records/25742321) (2026-12-20) combines
  the two historical answers with the parity construction in
  [Lean](https://github.com/dawncx0825/JSP000530-pinned-distances).
  This is the [third Palomar entry](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000013-v1.json)
  (2026-12-22).
* [Erdős Problem a Day](https://erdosproblemaday.com/problem/654)
  displays OPEN and a [partial report](https://erdosproblemaday.com/report/654)
  dated 2026-07-28. Later small cases include [f(7) = 4](https://zenodo.org/records/24755003)
  (2026-12-02) and [further notes](https://github.com/ukniusanqian-alt/erdos654-notes).
  [MathMining](https://mathmining.xyz/) indexes the same four verified
  submissions as the problem page.

| Submission date | Contributor | Scope of report |
| --- | --- | --- |
| 2026-12-24 | [jartox11](https://erdosproblemaday.com/submission/fawvfm) | Nine points in general position with at most five distances per pin. |
| 2026-12-27 | [Javi Lopez](https://erdosproblemaday.com/submission/abv4xw) | [Verification](https://github.com/Javilop/erdos-654-verification) of the historical answers and a deletion corollary. MathMining flags prior work. The submission explicitly excludes the near-one variants in general position. |
| 2026-12-28 | [Daniel Seijo](https://erdosproblemaday.com/submission/dnup5q) | A four-line construction giving f(n) ≤ ⌈(13n−3)/18⌉ for n ≥ 4 when collinearity is allowed. |
| 2026-12-28 | [Daniel Seijo](https://erdosproblemaday.com/submission/tmhuod) | Bounds for sets supported on few lines in two perpendicular directions, including a three-line construction. |

## Overlap and search coverage

[Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/39841d44327b8acc471a7fd4d51f07b7e3b41600/proofs)
includes a [general-position one-third proof](https://github.com/lefttosolve2/open-math-agents/blob/39841d44327b8acc471a7fd4d51f07b7e3b41600/proofs/Erdos654.erdos_654.variants.general_position.lean).
The [bisector cap](https://github.com/lefttosolve2/open-math-agents/blob/39841d44327b8acc471a7fd4d51f07b7e3b41600/proofs/Erdos654.erdos_654.variants.erdos_pach.R1.H2.lean)
overlaps `line_cap`. Other Erdős–Pach steps use a stronger hypothesis or
handle ε > 1. Related near-one subproblems include
[bisector counting](https://github.com/lefttosolve2/open-math-agents/blob/39841d44327b8acc471a7fd4d51f07b7e3b41600/proofs/Erdos654.erdos_654.variants.general_position_one_sub_eps.R1.H2.R1.H1.lean)
and [triangle removal](https://github.com/lefttosolve2/open-math-agents/blob/39841d44327b8acc471a7fd4d51f07b7e3b41600/proofs/Erdos654.erdos_654.variants.general_position_one_sub_eps.R1.H1.R1.H1.lean).
The present Lean proofs use Mathlib, including its triangle removal theorem.

* GitHub repository searches for [erdos-654](https://github.com/search?q=erdos-654&type=repositories)
  and [erdos_654](https://github.com/search?q=erdos_654&type=repositories)
  each returned 11 repositories. We also queried Lean code for `erdos_654`.
  Hits included the work above and a [research scaffold](https://github.com/vibemathing/problem-um-ep-654-erd-s-problem-654-efbede18).
* We examined the changed paths of 2,523 open [Formal Conjectures PRs](https://github.com/google-deepmind/formal-conjectures/pulls).
  Only [PR 7494](https://github.com/google-deepmind/formal-conjectures/pull/7494)
  touched the problem file. Its diff adds a geometry import.
* The [AI review directory](https://github.com/BoltonBailey/formal-conjectures-ai-review/tree/main/audits/FormalConjectures/ErdosProblems/654)
  contained seven statement audits. The [Erdős–Pach audit](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/main/audits/FormalConjectures/ErdosProblems/654/Erdos654-erdos_654-variants-erdos_pach.json)
  assigns severity 1 and discusses why both conditions apply. Neither of
  the two [open review PRs](https://github.com/BoltonBailey/formal-conjectures-ai-review/pulls)
  changed a file in that directory.

Search indexes can lag. A supplementary automated web search failed.
The named trackers, registry and GitHub checks above responded directly.
No priority claim is made.
