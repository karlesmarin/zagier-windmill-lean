# ZagierWindmill

Lean 4 formalization accompanying the note *Zagier's windmill counts classes of binary quadratic forms* (Carles Marín).

Setting: `n ≡ 1 (mod 4)` a positive non-square, `S(n) = {(x,y,z) ∈ ℤ_{>0}^3 : x² + 4yz = n}`, `ω` Zagier's windmill, `τ(x,y,z) = (x,z,y)`, `g = ω ∘ τ`. A point `t = (x,y,z)` is sent to the form `toForm t = [y, x, -z]` (triples `(A,B,C)` stand for `A u² + B u v + C v²`). `phi` is the Farey map on simple forms (`A > 0 > C`), `iota` the mirror, `rep` picks the representative with `B > 0`.

All statements are over `ℤ × ℤ × ℤ`, with `n` assumed non-square in the form `∀ k : ℤ, k ^ 2 ≠ n` (module `Farey`, `Lengths`, and `Orbits` for the orbit statements) or `¬ IsSquare n` (module `Bridge`, and `Orbits` for the two statements on classes, which also assume `0 < n`). The only axioms used are `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms` at the end of each module). No `sorry`, no `native_decide` (the finite checks use `decide +kernel`).

## What is proved

Module `ZagierWindmill/Farey.lean` (namespace `WindmillFarey`; imports only Mathlib):

| Lean name | Statement (one line) | Note |
|---|---|---|
| `T1_disc`, `T1_simple` | `phi` preserves the discriminant and simple forms (non-square `n`) | Farey map |
| `T2_invol`, `T2_disc`, `T2_simple`, `T3_comm` | `iota` is an involution, preserves discriminant and simplicity, commutes with `phi` | Lemma 3 (mirror) |
| `T4_windmill_farey`, `T5_semiconj` | `toForm (g (x,y,z)) = rep (phi (toForm (x,y,z)))`, and the same for any simple `Q` via `rep` | Theorem `thm:fold` |
| `B1_phi_act` | `phi` is a change of variables of `SL₂(ℤ)` | |
| `B2_left`, `B2_right` | `phi` is a bijection of simple forms, explicit inverse `phiInv` | |
| `windmill_windmill`, `B3_g_inj` | `ω` is an involution of `S(n)`; `g` is injective on `S(n)` | |
| `B4_orbit` | `toForm (g^[k] t) = rep (phi^[k] (toForm t))` | Theorem `thm:fold` (iterated) |
| `B5_iter`, `B5_fixed` | `τ` reverses orbits; an orbit containing `τ t` contains a fixed point of `τ` or `ω` | |
| `B6_cor9` | easy direction of Corollary 9: points of the principal orbit have `toForm t` representing `±1` | Corollary 9 |
| `L3_iota_act`, `L3_iota_equiv`, `L3_eval` | `iota Q` is `SL₂(ℤ)`-equivalent to `[-A, B, -C]` | Lemma 3 |
| `C11_count` | an orbit containing `τ t` has fixed points of `τ` and `ω` totalling exactly 2 over a period | Corollary 11 (combinatorial part) |
| `D1_229`, `D1_229_S`, `D1_229_card`, `D3_257`, `D3_401`, `D2_21_orbit`, `D2_21_S`, `D2_21_card`, `D2_form_ne_one`, `D2_form_val` | exact orbit decompositions of `S(229)`, `S(257)`, `S(401)`, `S(21)`; `3u²+3uv-v²` does not represent 1 but represents -1 | examples in the note |
| `sEnum_spec`, `sEnum_nodup`, `sEnum_finset` | `sEnum n` enumerates `S(n)` without repetition (for `n % 4 = 1`) | |

Module `ZagierWindmill/Bridge.lean` (namespace `WindmillBridge`; imports `Farey` and TauCeti):

| Lean name | Statement (one line) | Note |
|---|---|---|
| `C1_exists_reduced` | every `phi`-cycle of simple forms contains a Gauss-reduced form | Lemma `lem:cz` |
| `C1_reduced_is_simple` | a Gauss-reduced form with `A > 0` is simple and lies on a `phi`-cycle | Lemma `lem:cz` |
| `C2_two_steps`, `C2_reductionPerm_sq` | two Gauss reduction steps from a reduced form with `a > 0` are an iterate of `phi` | Lemma `lem:cz` |
| `C3` | two `SL₂(ℤ)`-equivalent simple forms of non-square discriminant `n` lie on the same `phi`-cycle | converse of Choie–Zagier |
| `Cor9_hard` | hard direction of Corollary 9 (below) | Corollary 9 |

`Cor9_hard`:

```lean
theorem Cor9_hard (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t)
    (hrep : ∃ u v : ℤ, WindmillFarey.eval (toForm t) u v = 1 ∨
                       WindmillFarey.eval (toForm t) u v = -1) :
    ∃ k : ℕ, g^[k] ((1 : ℤ), (1 : ℤ), (n - 1) / 4) = t
```

Together with `B6_cor9` this gives Corollary 9: `t ∈ S(n)` is on the orbit of `(1, 1, (n-1)/4)` iff `[y, x, -z]` represents `1` or `-1`.

Module `ZagierWindmill/Orbits.lean` (namespace `WindmillBridge`; imports `Bridge`). Here `𝒜` is the `SL₂(ℤ)`-class of `Q_t = toForm t`; by Lemma 3 the class of `iota Q_t` is `Θ𝒜`, the class of `[-A, B, -C]`.

| Lean name | Statement (one line) | Note |
|---|---|---|
| `dict_toForm`, `dict_ofForm`, `dict_bij`, `dict_iota_maps`, `dict_iota_no_fixed`, `dict_split`, `dict_sum_ne` | `toForm` is a bijection from `S(n)` onto the simple forms of discriminant `n` with `B > 0`; `iota` is a fixed-point-free involution of the simple forms, which split as those with `B > 0` and their mirrors; `A + B + C ≠ 0` | Lemma 1 |
| `thm_main_orbit`, `thm_main_orbit_neg` | `t, t'` are in the same `g`-orbit iff `Q_{t'}` is `SL₂(ℤ)`-equivalent to `Q_t` or to `iota Q_t` (equivalently, to `[-A, B, -C]`) | Theorem 6, first sentence |
| `G_lengths_half`, `G_lengths_same` | if `iota Q_t` lies on the `phi`-cycle of `Q_t`, the minimal period of `phi` at `Q_t` is twice that of `g` at `t`, and `phi^[j] Q_t = iota Q_t` iff `j ≡ M (mod L)` (the mirror is the half-turn); otherwise the two periods are equal | Theorem 6 (orbit lengths), Remark 7 |
| `mirror_on_cycle_iff`, `mirror_on_cycle_iff_neg`, `phi_period_pos` | `iota Q_t` lies on the `phi`-cycle of `Q_t` iff `iota Q_t` (equivalently `[-A, B, -C]`) is equivalent to `Q_t`, i.e. iff `Θ𝒜 = 𝒜`; the period of `phi` at `Q_t` is positive | Theorem 6 (links the length statements to `Θ𝒜 = 𝒜`) |
| `cor_special_fixed`, `cor_special_orbit`, `cor_special_full` | the orbit of `t` contains a fixed point of `τ` or `ω` iff it contains `τ t` iff `[A, -B, C]` is equivalent to `Q_t` or to `iota Q_t` | Corollary 10 |
| `exists_simple_equiv`, `exists_InS_equiv` | every form of positive non-square discriminant `n` is equivalent to a simple form; every pair of classes `{𝒜, Θ𝒜}` contains some `Q_{t'}` with `t' ∈ S(n)` | used in Lemma 2 and Theorem 6 |

Module `ZagierWindmill/Lengths.lean` (namespace `WindmillLengths`; imports `Orbits`). For a simple form `Q = [A, B, C]` of non-square discriminant `n`, `alpha Q = (B + √n)/(2A)`; `cfQuot Q = ⌊(B + ⌊√n⌋)/(2A)⌋` and `cfStep Q = iota (Q(X - aY, Y))` with `a = cfQuot Q` are, in integers, the partial quotient and the step of the ordinary continued fraction of `alpha Q`.

| Lean name | Statement (one line) | Note |
|---|---|---|
| `cfQuot_eq_floor`, `alpha_cfStep` | `cfQuot Q = ⌊alpha Q⌋` and `alpha (cfStep Q) = 1 / (alpha Q - cfQuot Q)` | Corollary 12(b), setting |
| `cfQuot_spec`, `cfQuot_eq_of` | `cfQuot Q` is the unique `a ≥ 0` with `Q(a, -1) < 0 < Q(a + 1, -1)` | |
| `phiInv_block` | `phiInv^[cfQuot Q] Q = iota (cfStep Q)`: one partial quotient is a block of `x ↦ x - 1` steps of `Φ_CZ` | proof of Corollary 12(b) |
| `lengths_cf`, `lengths_cf_even`, `lengths_cf_odd` | if `Q` is a periodic point of `cfStep` of minimal period `r`, the minimal period of `phi` at `Q` is `Σ_{j<r} cfQuot (cfStep^[j] Q)` for `r` even and twice that for `r` odd | Corollary 12(b) |
| `cfStep_eventually_periodic`, `lengths_cf_eventually` | for any simple `Q` some `cfStep^[k] Q` is periodic, and the formula holds with the period read from `cfStep^[k] Q` | Corollary 12(b), any simple `Q` |
| `ex229_principal`, `ex229_seven` | `[1, 15, -1]` (period `(15)`) has `phi`-period 30; `[3, 11, -9]` (period `(4, 2, 1)`) has `phi`-period 14 | example after Corollary 12 |

Not formalized: the translation from classes of forms to `Pic(𝒪_{n/d²})` (class numbers, `Pic[2]`), which the note takes from the literature, and the sign clause of Corollary 9. In Corollary 12(b) the period `r` is the minimal period of the complete quotients (`cfStep`); that it equals the minimal period of the sequence of partial quotients is the classical uniqueness of continued fraction expansions, not formalized here. Corollary 12(a) (the "minus" continued fraction) is not formalized.

## Dependencies

- [TauCeti](https://github.com/TauCetiProject/TauCeti), commit `f98bd9c3c208db35fc8f57a4d28b8c152fb83008`, Apache 2.0. The reduction theory of indefinite forms (`TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction`: Gauss reduction step, `reductionPerm`, `sameCycle_reductionPerm_of_smul_eq`) is TauCeti's; it is used here, not reproved.
- Mathlib, at the revision pinned by TauCeti.
- Toolchain: `leanprover/lean4:v4.37.0-rc1`.

## Build

```
lake build ZagierWindmill
```

This fetches TauCeti and Mathlib (use `lake exe cache get` from the Mathlib package to download its build cache). `lake-manifest.json` pins TauCeti at the commit above.

To build against a local TauCeti clone instead (what was done while developing), copy `lakefile.local.toml`-style settings: replace the `[[require]]` block by

```
[[require]]
name = "TauCeti"
path = "../path/to/TauCeti"
```

and, to reuse the clone's Mathlib, add `packagesDir = "../path/to/TauCeti/.lake/packages"`. Lake also needs a `lake-manifest.json` whose TauCeti entry is the local path (the committed manifest pins the git revision); keep a copy of the committed one and restore it afterwards. Then `lake -f lakefile.local.toml build ZagierWindmill`.

## Notes

- Comments and docstrings in the sources are in Spanish.
- `Farey.lean` was developed on Lean 4.35 with concrete Mathlib imports and compiles unchanged on 4.37; there the build prints linter warnings (some `try` that do nothing on 4.37, deprecations in `Bridge`), no errors.
- A fresh clone with the committed manifest was built from scratch (TauCeti and Mathlib fetched by git, Mathlib's cache): 0 errors, standard axioms only.

## License

Apache 2.0 (see `LICENSE`).

I worked with an AI assistant.
