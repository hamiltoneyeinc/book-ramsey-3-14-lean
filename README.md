# Lean 4.36.0 proof of R(B_3, B_14) ≤ 32

The proof target states that every graph on 32 vertices contains the book `B_3`, or its complement contains the book `B_14`. The upper bound and the known 31-vertex witness give `R(B_3, B_14) = 32`.

- Author: Christopher Hamilton (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))
- Release tag: `v1.0.0` (pinned 40-hex commit recorded in the Leaps in Bounds certificate)
- Archive and preprint: `10.5281/zenodo.25669197`
- Target record: `book-ramsey-3-14`, upper bound 32, in [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds)

## Status

`Complete: all 36 roots closed, unconditional upper32 and upper32_mathlib proved and replayed`

| Part | State |
|---|---|
| Structural reduction (`noSpoke`, `noTall`, `faceRequired_unconditional`, `upper32_of_maximal_face`) | Complete. 165 modules, 1,002,660 bytes, 165 of 165 single-module kernel replays pass. |
| Inherited base | 217 modules, including `censusCover` and `Phase11.seven`. |
| Full replay with the parallel kernel checker | `27949.9` seconds, peak `19.36` GiB. |

## The theorem

```lean
theorem LeapsInBounds.Proofs.B314.Search.upper32 :
    LeapsInBounds.BookRamsey.UpperBound 3 14 32
```

`Search.upper32_mathlib` states the same bound with `UpperBound` and `HasBook` unfolded into Mathlib predicates. `LeapsInBounds/Proofs/B314/StatementMatch.lean` proves the match with the trusted statement by `Iff.rfl`:

```lean
theorem statement :
    LeapsInBounds.BookRamsey.UpperBound 3 14 32 ↔
    ∀ G : SimpleGraph (Fin 32),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 3 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 32), s.card = 14 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Iff.rfl
```

The upstream checker permits `propext`, `Classical.choice` and `Quot.sound`.
The source screening checks for `meta import Lean`, `Lean.Elab`, `elabCommand`,
`evalExpr`, `implemented_by`, `sorry`, `sorryAx`, custom `axiom` declarations
and `native_decide`.

## Architecture

```
Statements/BookRamsey.lean      trusted statement, unchanged from upstream
        |
Proofs/B314/NoSpoke.lean        structural reduction: an avoiding colouring has an
        |                       all-full 11-11-11 face and no tall edge
Proofs/B314/CensusCover.lean    each maximal face layout matches one of 36 roots
        |
CoreEval -> CoreBridge          evaluator on the Lean core library, with a proof that
        |                       it agrees with the board semantics
leaves -> joins                 kernel-evaluated exclusion tapes for 29 roots
        |                       seven direct exclusions from Phase11Ranks
Proofs/B314/FullP.lean          dispatcher: 36 exclusions give Search.upper32
```

- **Reduction.** The red degrees are in `[9, 12]` and the degree sum is in `[332, 374]`. No full edge has end degrees 12 and 11, and no wheel of length 8 to 12 exists. Thus an all-full face of three degree-11 vertices exists.
- **Census.** A maximal layout of such a face matches one of 36 listed column keys (roots).
- **Root exclusions.** Seven roots are excluded directly in `Phase11Ranks` (`Phase11.seven`), and each of the remaining 29 roots is excluded by a compact sparse-trace evaluation bridged into `CoreBridge`. Lean replays the 29 traces with `CoreEval` by `decide +kernel`. The soundness theorem holds for every tape.
- **Leaves and joins.** Each leaf module checks a block of consecutive instructions and omits the unchanged suffix of the board list. Balanced joins compose the leaves, and Lean checks the board equality at each boundary.

## Layout

| Path | Content |
|---|---|
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Copied unchanged from upstream `formal/`. Lean 4.36.0 and the upstream Mathlib pin. |
| `LeapsInBounds/Statements/BookRamsey.lean` | Trusted statement, unchanged. |
| `LeapsInBounds/Proofs/B314/` | Proof modules: `8,775` files, `204,134,725` bytes. |
| `scripts/check_lean.lean` | Upstream serial checker from commit `d2293e74fccc55799e9317ca1029a3782ab8bc92`. |
| `scripts/Parallel.lean` | Parallel adaptation of `scripts/check_lean.lean` replaying independent leaf modules concurrently. |
| `replays/book-ramsey-3-14.json` | The two upper-bound theorems and statement match at 32 and 31. |
| `replays/check.py` | Serial runner for the full replay. |
| `replays/check_parallel.py` | Parallel runner invoking `scripts/Parallel.lean`. |
| `replays/author-result.json` | Raw output of the author's replay. |
| `SHA256SUMS.txt` | SHA-256 of every source file. |

The upstream serial checker (`scripts/check_lean.lean`) SHA-256 is `671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd`.
The parallel checker (`scripts/Parallel.lean`) SHA-256 is `46e54a131d52d8ed341147ab3cf32de232bf96e85bdcb5e7e9d0a89fc5f4017c`.
The manifest pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Reproduce

The full replay requires Linux, `elan`, Python 3 and about `19.36` GiB of memory.

1. Clone the repository and check out the pinned commit.

   ```bash
   git clone https://github.com/hamiltoneyeinc/book-ramsey-3-14-lean b314-upper-32
   cd b314-upper-32
   git checkout v1.0.0
   ```

2. Verify the source hashes, get the Mathlib cache, and build the proof.

   ```bash
   sha256sum -c SHA256SUMS.txt
   lake exe cache get
   lake build
   ```

3. Run the full replay.

   ```bash
   python3 -B replays/check_parallel.py
   ```

   The runner invokes `scripts/Parallel.lean` (adapted from upstream `scripts/check_lean.lean` at commit `d2293e74fccc55799e9317ca1029a3782ab8bc92` to replay the 8,489 independent leaf modules in parallel and verify every kernel-checked declaration before replaying conclusions).
   The checker must accept all three requests at 32 and report three type errors at 31.
   The runner writes the checker output and replay time to `replays/author-result.json`.

4. Optional: check the entry module and print its axioms.

   ```bash
   lake build --wfail LeapsInBounds.Proofs.B314.FullP
   lake env leanchecker LeapsInBounds.Proofs.B314.FullP
   printf 'import LeapsInBounds.Proofs.B314.FullP\n#print axioms LeapsInBounds.Proofs.B314.Search.upper32\n' | lake env lean --stdin
   ```

   The axiom report for the pinned proof is `[propext, Classical.choice, Quot.sound]`.

5. To verify the upstream pin, compare the checker and statement with the files at the upstream commit above.

## Related material

- The preprint and the archive `10.5281/zenodo.25669197` contain the exhaustive C++ search for all 36 roots (299.76 s, no avoiding colouring) and the 31-vertex positive control.
- Leaps in Bounds merged `R(B_4, B_10) ≤ 28` by the same author in pull request #810.

## Disclosure

Found and formalised with AI agents under the direction of the submitter, who ran the verification checks.

## License and citation

MIT license. See `LICENSE`. To cite this work, use `CITATION.cff` or `10.5281/zenodo.25669197`.

