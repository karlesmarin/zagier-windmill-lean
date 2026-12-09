import ZagierWindmill.Bridge

/-!
# Fase E: el Teorema principal (primera parte), en el lenguaje de formas

Dos puntos `t, t' ∈ S(n)` están en la misma `g`-órbita si y solo si la forma `Q_{t'} = toForm t'` es
`SL₂(ℤ)`-equivalente a `Q_t` o a su espejo `ι Q_t` (la clase `Θ𝒜`, que por el Lema 3 es la clase de
`[-A, B, -C]`).  Sin la parte de longitudes ni la biyección con `Pic`.
-/

namespace WindmillBridge

open WindmillFarey

/-- Cambiar los cuatro coeficientes de `act` por otros iguales. -/
lemma act_congr (Q : ℤ × ℤ × ℤ) (a b c d a' b' c' d' : ℤ)
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    act Q a b c d = act Q a' b' c' d' := by
  subst h1 h2 h3 h4
  rfl

/-- Lema 3 en términos de equivalencia: `ι Q ∼ Q'` si y solo si `[-A, B, -C] ∼ Q'`. -/
lemma equiv_iota_neg (Q Q' : ℤ × ℤ × ℤ) :
    (∃ a b c d : ℤ, a * d - b * c = 1 ∧ Q' = act (iota Q) a b c d) ↔
    (∃ a b c d : ℤ, a * d - b * c = 1 ∧ Q' = act (-Q.1, Q.2.1, -Q.2.2) a b c d) := by
  constructor
  · rintro ⟨a, b, c, d, hdet, he⟩
    rw [L3_iota_act, act_comp] at he
    exact ⟨0 * a + 1 * c, 0 * b + 1 * d, -1 * a + 0 * c, -1 * b + 0 * d, by linarith, he⟩
  · rintro ⟨a, b, c, d, hdet, he⟩
    have hinv := act_inv (-Q.1, Q.2.1, -Q.2.2) 0 1 (-1) 0 L3_det
    rw [← L3_iota_act Q] at hinv
    rw [← hinv, act_comp] at he
    exact ⟨0 * a + -1 * c, 0 * b + -1 * d, -(-1) * a + 0 * c, -(-1) * b + 0 * d, by linarith, he⟩

/-- **Teorema principal, primera parte** (nota, `thm:main`): `t, t' ∈ S(n)` están en la misma
`g`-órbita si y solo si `Q_{t'}` es `SL₂(ℤ)`-equivalente a `Q_t` o a `ι Q_t`. -/
theorem thm_main_orbit (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t t' : ℤ × ℤ × ℤ) (ht : InS n t) (ht' : InS n t') :
    (∃ k : ℕ, g^[k] t = t') ↔
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ toForm t' = act (toForm t) a b c d) ∨
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ toForm t' = act (iota (toForm t)) a b c d) := by
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
  obtain ⟨hs', hd', hb'⟩ := toForm_props n t' ht'
  have hrep' : rep (toForm t') = toForm t' := by simp [rep, hb']
  constructor
  · rintro ⟨k, hk⟩
    have hB := B4_orbit n hn h4 t ht k
    rw [hk] at hB
    by_cases hpos : 0 < (phi^[k] (toForm t)).2.1
    · left
      have hr : rep (phi^[k] (toForm t)) = phi^[k] (toForm t) := by
        simp only [rep, hpos, ↓reduceIte]
      rw [hr] at hB
      obtain ⟨a, b, c, d, hdet, he⟩ := phi_iter_equiv (toForm t) k
      exact ⟨a, b, c, d, hdet, hB.trans he⟩
    · right
      have hr : rep (phi^[k] (toForm t)) = iota (phi^[k] (toForm t)) := by
        simp only [rep, hpos, ↓reduceIte]
      rw [hr, ← phi_iter_iota n hn _ hs hd k] at hB
      obtain ⟨a, b, c, d, hdet, he⟩ := phi_iter_equiv (iota (toForm t)) k
      exact ⟨a, b, c, d, hdet, hB.trans he⟩
  · have key : ∀ k : ℕ, (phi^[k] (toForm t) = toForm t' ∨ phi^[k] (iota (toForm t)) = toForm t') →
        ∃ k : ℕ, g^[k] t = t' := by
      rintro k (h | h)
      · refine ⟨k, ?_⟩
        have hB := B4_orbit n hn h4 t ht k
        rw [h, hrep'] at hB
        have := congrArg ofForm hB
        rwa [ofForm_toForm, ofForm_toForm] at this
      · refine ⟨k, ?_⟩
        have hB := B4_orbit n hn h4 t ht k
        rw [phi_iter_iota n hn _ hs hd k] at h
        have hPk := (phi_iter_simple n hn _ hs hd k).2
        have hne := B_ne_zero n h4 _ hPk
        rw [← rep_iota _ hne, h, hrep'] at hB
        have := congrArg ofForm hB
        rwa [ofForm_toForm, ofForm_toForm] at this
    rintro (⟨a, b, c, d, hdet, he⟩ | ⟨a, b, c, d, hdet, he⟩)
    · obtain ⟨k, hk⟩ := C3 hn' (toForm t) (toForm t') hs hd hs' hd' ⟨a, b, c, d, hdet, he⟩
      exact key k (Or.inl hk)
    · obtain ⟨k, hk⟩ := C3 hn' (iota (toForm t)) (toForm t') (T2_simple _ hs)
        ((T2_disc _).trans hd) hs' hd' ⟨a, b, c, d, hdet, he⟩
      exact key k (Or.inr hk)

/-- Variante con `[-A, B, -C]` en lugar de `ι` (Lema 3). -/
theorem thm_main_orbit_neg (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t t' : ℤ × ℤ × ℤ) (ht : InS n t) (ht' : InS n t') :
    (∃ k : ℕ, g^[k] t = t') ↔
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ toForm t' = act (toForm t) a b c d) ∨
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧
        toForm t' = act (-(toForm t).1, (toForm t).2.1, -(toForm t).2.2) a b c d) := by
  rw [thm_main_orbit n hn h4 t t' ht ht']
  exact or_congr_right (equiv_iota_neg (toForm t) (toForm t'))

/-! ## Fase F: Corolario `cor:special`, en el lenguaje de formas -/

/-- La forma opuesta `[A, -B, C]` (clase inversa `𝒜⁻¹`). -/
def opp (Q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (Q.1, -Q.2.1, Q.2.2)

/-- `ι (Q ∘ M) = (ι Q) ∘ M'`, con `M' = (d c; b a)` (conjugada de `M` por el intercambio). -/
lemma iota_act (Q : ℤ × ℤ × ℤ) (a b c d : ℤ) :
    iota (act Q a b c d) = act (iota Q) d c b a := by
  obtain ⟨A, B, C⟩ := Q
  simp only [iota, act, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- `ι P ∼ Q` si y solo si `P ∼ ι Q`. -/
lemma iota_equiv_iff (P Q : ℤ × ℤ × ℤ) :
    (∃ a b c d : ℤ, a * d - b * c = 1 ∧ iota P = act Q a b c d) ↔
    (∃ a b c d : ℤ, a * d - b * c = 1 ∧ P = act (iota Q) a b c d) := by
  constructor
  · rintro ⟨a, b, c, d, hdet, he⟩
    refine ⟨d, c, b, a, by linarith, ?_⟩
    rw [← iota_act, ← he, T2_invol]
  · rintro ⟨a, b, c, d, hdet, he⟩
    refine ⟨d, c, b, a, by linarith, ?_⟩
    rw [he, iota_act, T2_invol]

lemma toForm_tau (t : ℤ × ℤ × ℤ) : toForm (tau t) = iota (opp (toForm t)) := by
  obtain ⟨x, y, z⟩ := t
  simp [toForm, tau, iota, opp]

/-- **Corolario `cor:special` (ii)⇔(iii) en formas**: para `t ∈ S(n)`, la órbita de `t` contiene
`τ t` si y solo si la forma opuesta `[A, -B, C]` de `Q_t = [A, B, C]` (clase `𝒜⁻¹`) es
`SL₂(ℤ)`-equivalente a `Q_t` o a `ι Q_t` (es decir `𝒜⁻¹ ∈ {𝒜, Θ𝒜}`). -/
theorem cor_special_orbit (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) :
    (∃ k : ℕ, g^[k] t = tau t) ↔
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ opp (toForm t) = act (toForm t) a b c d) ∨
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ opp (toForm t) = act (iota (toForm t)) a b c d) := by
  rw [thm_main_orbit n hn h4 t (tau t) ht (tau_mem n t ht), toForm_tau]
  have h1 := iota_equiv_iff (opp (toForm t)) (toForm t)
  have h2 := iota_equiv_iff (opp (toForm t)) (iota (toForm t))
  rw [T2_invol] at h2
  rw [h1, h2]
  exact or_comm

/-! ## Fase G: longitudes de las órbitas (parte de longitudes de `thm:main`, sin Pic)

`L = minimalPeriod phi (toForm t)`, `M = minimalPeriod g t`.  Si el espejo `ι Q_t` está en la
`Φ`-órbita de `Q_t`, entonces `L = 2 M` y `ι Q_t = Φ^M Q_t` (media vuelta); si no, `L = M`. -/

lemma per_dvd {α : Type*} (f : α → α) (x : α) (k : ℕ) :
    f^[k] x = x ↔ Function.minimalPeriod f x ∣ k :=
  Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- `g^k t = t` si y solo si `Φ^k Q_t ∈ {Q_t, ι Q_t}` (porque `ρ` identifica `R` con `ι R`). -/
lemma g_iter_eq_self_iff (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) (k : ℕ) :
    g^[k] t = t ↔
      (phi^[k] (toForm t) = toForm t ∨ phi^[k] (toForm t) = iota (toForm t)) := by
  obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
  have hB := B4_orbit n hn h4 t ht k
  have hQne : (toForm t).2.1 ≠ 0 := B_ne_zero n h4 _ hd
  have hPk := (phi_iter_simple n hn _ hs hd k).2
  have hne := B_ne_zero n h4 _ hPk
  have hrepQ : rep (toForm t) = toForm t := by simp [rep, hb]
  constructor
  · intro h
    rw [h] at hB
    by_cases hpos : 0 < (phi^[k] (toForm t)).2.1
    · left
      have hr : rep (phi^[k] (toForm t)) = phi^[k] (toForm t) := by
        simp only [rep, hpos, ↓reduceIte]
      rw [hr] at hB
      exact hB.symm
    · right
      have hr : rep (phi^[k] (toForm t)) = iota (phi^[k] (toForm t)) := by
        simp only [rep, hpos, ↓reduceIte]
      rw [hr] at hB
      have h2 := congrArg iota hB
      rw [T2_invol] at h2
      exact h2.symm
  · intro h
    have h1 : toForm (g^[k] t) = toForm t := by
      rw [hB]
      rcases h with h | h
      · rw [h, hrepQ]
      · rw [← rep_iota _ hne, h, T2_invol, hrepQ]
    have h2 := congrArg ofForm h1
    rwa [ofForm_toForm, ofForm_toForm] at h2

/-- Sin espejo en la `Φ`-órbita de `Q_t`: los periodos mínimos de `Φ` en `Q_t` y de `g` en `t`
coinciden. -/
theorem G_lengths_same (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t)
    (hno : ∀ j : ℕ, phi^[j] (toForm t) ≠ iota (toForm t)) :
    Function.minimalPeriod phi (toForm t) = Function.minimalPeriod g t := by
  have hk := g_iter_eq_self_iff n hn h4 t ht
  have eq : ∀ k : ℕ, Function.minimalPeriod g t ∣ k ↔
      Function.minimalPeriod phi (toForm t) ∣ k := by
    intro k
    rw [← per_dvd g t k, ← per_dvd phi (toForm t) k, hk k]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (hno k)
    · intro h; exact Or.inl h
  exact Nat.dvd_antisymm ((eq _).1 dvd_rfl) ((eq _).2 dvd_rfl)

lemma phi_iter_eq_dvd {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (a b : ℕ) (h : phi^[a] Q = phi^[b] Q) (hab : a ≤ b) :
    Function.minimalPeriod phi Q ∣ b - a := by
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h2 : phi^[a] (phi^[d] Q) = phi^[a] Q := by
    rw [← Function.iterate_add_apply]; exact h.symm
  have h3 : phi^[d] Q = Q :=
    phi_iter_inj hn' a _ _ (phi_iter_simple n hn Q hs hd d).1
      (phi_iter_simple n hn Q hs hd d).2 hs hd h2
  rw [Nat.add_sub_cancel_left]
  exact (per_dvd phi Q d).1 h3

/-- Con espejo en la `Φ`-órbita: `L = 2 M`, y `Φ^j Q_t = ι Q_t ↔ j ≡ M (mod L)`: el espejo es
la media vuelta `Φ^M` (nota, `rem:halfturn`). -/
theorem G_lengths_half (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t)
    (hex : ∃ j : ℕ, phi^[j] (toForm t) = iota (toForm t)) :
    Function.minimalPeriod phi (toForm t) = 2 * Function.minimalPeriod g t ∧
    ∀ j : ℕ, phi^[j] (toForm t) = iota (toForm t) ↔
      j ≡ Function.minimalPeriod g t [MOD Function.minimalPeriod phi (toForm t)] := by
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
  have hQne : (toForm t).2.1 ≠ 0 := B_ne_zero n h4 _ hd
  have hiQ : iota (toForm t) ≠ toForm t := T2_ne _ hQne
  have hk := g_iter_eq_self_iff n hn h4 t ht
  obtain ⟨N, hNpos, hN⟩ := phi_periodic hn' (toForm t) hs hd
  have hLpos : 0 < Function.minimalPeriod phi (toForm t) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨N, hNpos, hN⟩
  have hMpos : 0 < Function.minimalPeriod g t :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨N, hNpos, (hk N).2 (Or.inl hN)⟩
  obtain ⟨j, hj⟩ := hex
  have hMj : Function.minimalPeriod g t ∣ j := (per_dvd g t j).1 ((hk j).2 (Or.inr hj))
  have hgM : g^[Function.minimalPeriod g t] t = t := (per_dvd g t _).2 dvd_rfl
  have hMiota : phi^[Function.minimalPeriod g t] (toForm t) = iota (toForm t) := by
    rcases (hk _).1 hgM with h | h
    · exfalso
      have hLM : Function.minimalPeriod phi (toForm t) ∣ Function.minimalPeriod g t :=
        (per_dvd phi (toForm t) _).1 h
      have h5 : phi^[j] (toForm t) = toForm t := (per_dvd phi (toForm t) j).2 (hLM.trans hMj)
      exact hiQ (hj.symm.trans h5)
    · exact h
  have h2M : phi^[2 * Function.minimalPeriod g t] (toForm t) = toForm t := by
    rw [two_mul, Function.iterate_add_apply, hMiota, phi_iter_iota n hn _ hs hd, hMiota, T2_invol]
  have hLdvd : Function.minimalPeriod phi (toForm t) ∣ 2 * Function.minimalPeriod g t :=
    (per_dvd phi (toForm t) _).1 h2M
  have hphiL : phi^[Function.minimalPeriod phi (toForm t)] (toForm t) = toForm t :=
    (per_dvd phi (toForm t) _).2 dvd_rfl
  have hML : Function.minimalPeriod g t ∣ Function.minimalPeriod phi (toForm t) :=
    (per_dvd g t _).1 ((hk _).2 (Or.inl hphiL))
  obtain ⟨r, hr⟩ := hML
  have hr2 : r ∣ 2 := by
    have h6 : Function.minimalPeriod g t * r ∣ Function.minimalPeriod g t * 2 := by
      rw [← hr, mul_comm (Function.minimalPeriod g t) 2]; exact hLdvd
    exact (Nat.mul_dvd_mul_iff_left hMpos).1 h6
  have hL2 : Function.minimalPeriod phi (toForm t) = 2 * Function.minimalPeriod g t := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hr2 with h1 | h1
    · exfalso
      rw [h1, mul_one] at hr
      have h7 : Function.minimalPeriod phi (toForm t) ∣ Function.minimalPeriod g t := by
        exact ⟨1, by omega⟩
      have h8 := (per_dvd phi (toForm t) _).2 h7
      exact hiQ (hMiota.symm.trans h8)
    · rw [h1] at hr
      omega
  refine ⟨hL2, ?_⟩
  have hper : Function.IsPeriodicPt phi (Function.minimalPeriod phi (toForm t)) (toForm t) :=
    Function.isPeriodicPt_minimalPeriod phi (toForm t)
  have key : ∀ a b : ℕ, a < Function.minimalPeriod phi (toForm t) →
      b < Function.minimalPeriod phi (toForm t) →
      phi^[a] (toForm t) = phi^[b] (toForm t) → a = b := by
    intro a b ha hb h
    rcases le_total a b with hab | hab
    · have h9 := phi_iter_eq_dvd hn _ hs hd a b h hab
      have h10 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt h9 (by omega)
      omega
    · have h9 := phi_iter_eq_dvd hn _ hs hd b a h.symm hab
      have h10 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt h9 (by omega)
      omega
  intro j'
  constructor
  · intro h
    have h1 : phi^[j' % Function.minimalPeriod phi (toForm t)] (toForm t) =
        phi^[Function.minimalPeriod g t % Function.minimalPeriod phi (toForm t)] (toForm t) := by
      rw [hper.iterate_mod_apply, hper.iterate_mod_apply, h, hMiota]
    exact key _ _ (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) h1
  · intro h
    have h' : j' % Function.minimalPeriod phi (toForm t) =
        Function.minimalPeriod g t % Function.minimalPeriod phi (toForm t) := h
    rw [← hper.iterate_mod_apply j', h', hper.iterate_mod_apply, hMiota]

/-! ## Fase H: `cor:special`, (i) ⇔ (ii) y el enunciado completo -/

/-- (i) ⇔ (ii): la órbita de `t` contiene `τ t` si y solo si contiene un punto fijo de `τ` o de
`windmill` (órbita especial). -/
theorem cor_special_fixed (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) :
    (∃ k : ℕ, g^[k] t = tau t) ↔
      ∃ j : ℕ, (tau (g^[j] t) = g^[j] t ∨ windmill (g^[j] t) = g^[j] t) := by
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  constructor
  · rintro ⟨m, hm⟩
    rcases B5_fixed n hn h4 t ht m hm with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, Or.inl hj⟩
    · exact ⟨j, Or.inr hj⟩
  · rintro ⟨j, hj | hj⟩
    · have it := B5_iter n hn h4 t ht j
      rw [hj] at it
      exact ⟨j + j, by rw [Function.iterate_add_apply]; exact it⟩
    · obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
      obtain ⟨N, hNpos, hN⟩ := phi_periodic hn' (toForm t) hs hd
      have hgN : g^[N] t = t := (g_iter_eq_self_iff n hn h4 t ht N).2 (Or.inl hN)
      have hτN : g^[N] (tau t) = tau t := by
        have h5 := B5_iter n hn h4 t ht N
        rwa [hgN] at h5
      have it := B5_iter n hn h4 t ht j
      have h1 : g (tau (g^[j] t)) = g^[j] t := by
        show windmill (tau (tau (g^[j] t))) = _
        rw [tau_tau]; exact hj
      have h2 : g (tau t) = g^[j + j] t := by
        rw [← it, ← Function.iterate_succ_apply' g j, Function.iterate_succ_apply, h1,
          Function.iterate_add_apply]
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      refine ⟨N' + (j + j), ?_⟩
      rw [Function.iterate_add_apply, ← h2, ← Function.iterate_succ_apply]
      exact hτN

/-- **Corolario `cor:special`, (i) ⇔ (iii)**: la órbita de `t` es especial (contiene un punto fijo
de `τ` o de `windmill`) si y solo si `[A, -B, C]` es `SL₂(ℤ)`-equivalente a `Q_t` o a `ι Q_t`. -/
theorem cor_special_full (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) :
    (∃ j : ℕ, (tau (g^[j] t) = g^[j] t ∨ windmill (g^[j] t) = g^[j] t)) ↔
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ opp (toForm t) = act (toForm t) a b c d) ∨
      (∃ a b c d : ℤ, a * d - b * c = 1 ∧ opp (toForm t) = act (iota (toForm t)) a b c d) :=
  (cor_special_fixed n hn h4 t ht).symm.trans (cor_special_orbit n hn h4 t ht)

/-! ## Fase I: toda clase de discriminante `n` corta `Σ(n)` (lema `lem:cz`) -/

section PhaseI

open TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-- Recíproco de `toB_act`: todo `γ ∈ SL₂(ℤ)` es de la forma `act` con determinante `1`. -/
lemma act_of_smul (Q : ℤ × ℤ × ℤ) (γ : SL(2, ℤ)) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ toB (act Q a b c d) = γ • toB Q := by
  have h := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at h
  refine ⟨γ 1 1, -γ 0 1, -γ 1 0, γ 0 0, by linear_combination h, ?_⟩
  ext
  · show Q.1 * (γ 1 1) ^ 2 + Q.2.1 * (γ 1 1) * (-γ 1 0) + Q.2.2 * (-γ 1 0) ^ 2 = (γ • toB Q).a
    rw [smul_a]; simp only [toB]; ring
  · show 2 * Q.1 * (γ 1 1) * (-γ 0 1) + Q.2.1 * ((γ 1 1) * (γ 0 0) + (-γ 0 1) * (-γ 1 0)) +
      2 * Q.2.2 * (-γ 1 0) * (γ 0 0) = (γ • toB Q).b
    rw [smul_b]; simp only [toB]; ring
  · show Q.1 * (-γ 0 1) ^ 2 + Q.2.1 * (-γ 0 1) * (γ 0 0) + Q.2.2 * (γ 0 0) ^ 2 = (γ • toB Q).c
    rw [smul_c]; simp only [toB]; ring

/-- **Toda forma de discriminante `n` (no cuadrado, positivo) es `SL₂(ℤ)`-equivalente a una forma
simple** (`A > 0`, `C < 0`).  Gauss (TauCeti) da una reducida (`A C < 0`); si `A < 0` se rota con
`(0 1; -1 0)`. -/
theorem exists_simple_equiv {n : ℤ} (hn : ¬ IsSquare n) (hpos : 0 < n) (Q : ℤ × ℤ × ℤ)
    (hd : disc Q = n) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ simple (act Q a b c d) := by
  have hD : (toB Q).discrim = n := by rw [discrim_toB, hd]
  obtain ⟨γ, hγ⟩ := exists_smul_isGaussReduced (toB Q) (by rw [hD]; exact hpos)
    (by rw [hD]; exact hn)
  obtain ⟨a, b, c, d, hdet, hR⟩ := act_of_smul Q γ
  rw [← hR] at hγ
  have hac : (act Q a b c d).1 * (act Q a b c d).2.2 < 0 := hγ.1
  by_cases hA : 0 < (act Q a b c d).1
  · exact ⟨a, b, c, d, hdet, hA, by nlinarith⟩
  · have e : act Q (a * 0 + b * (-1)) (a * 1 + b * 0) (c * 0 + d * (-1)) (c * 1 + d * 0) =
        act (act Q a b c d) 0 1 (-1) 0 := (act_comp Q a b c d 0 1 (-1) 0).symm
    refine ⟨a * 0 + b * (-1), a * 1 + b * 0, c * 0 + d * (-1), c * 1 + d * 0,
      by linear_combination hdet, ?_⟩
    rw [e]
    generalize act Q a b c d = R at hac hA ⊢
    obtain ⟨A, B, C⟩ := R
    simp only at hac hA
    have hA' : A < 0 := by
      by_contra h
      have h0 : A = 0 := by omega
      rw [h0] at hac
      simp at hac
    simp only [simple, act]
    constructor <;> nlinarith

lemma InS_ofForm (n : ℤ) (S : ℤ × ℤ × ℤ) (hs : simple S) (hd : disc S = n)
    (hb : 0 < S.2.1) : InS n (ofForm S) := by
  obtain ⟨A, B, C⟩ := S
  obtain ⟨hA, hC⟩ := hs
  simp only at hA hC
  unfold disc at hd
  simp only at hd hb
  refine ⟨hb, hA, by show 0 < -C; omega, ?_⟩
  show B ^ 2 + 4 * A * (-C) = n
  linarith

/-- **Todo par `{𝒜, Θ𝒜}` corta `S(n)`**: para toda forma `Q` de discriminante `n` existe
`t' ∈ S(n)` con `Q_{t'}` equivalente a `Q` o a `ι Q` (`rep` elige entre `R` y `ι R`).  Esto NO es
`lem:cz` literal; lo literal de `lem:cz` («toda clase corta `Σ(n)`») es `exists_simple_equiv`. -/
theorem exists_InS_equiv {n : ℤ} (hn : ¬ IsSquare n) (hpos : 0 < n) (h4 : n % 4 = 1)
    (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) :
    ∃ t' : ℤ × ℤ × ℤ, InS n t' ∧
      ((∃ a b c d : ℤ, a * d - b * c = 1 ∧ toForm t' = act Q a b c d) ∨
       (∃ a b c d : ℤ, a * d - b * c = 1 ∧ toForm t' = act (iota Q) a b c d)) := by
  obtain ⟨a, b, c, d, hdet, hs⟩ := exists_simple_equiv hn hpos Q hd
  have hRd : disc (act Q a b c d) = n := (act_disc Q a b c d (Or.inl hdet)).trans hd
  have hB := B_ne_zero n h4 _ hRd
  refine ⟨ofForm (rep (act Q a b c d)), ?_, ?_⟩
  · by_cases hb : 0 < (act Q a b c d).2.1
    · have e : rep (act Q a b c d) = act Q a b c d := by simp [rep, hb]
      rw [e]
      exact InS_ofForm n _ hs hRd hb
    · have e : rep (act Q a b c d) = iota (act Q a b c d) := by simp [rep, hb]
      rw [e]
      refine InS_ofForm n _ (T2_simple _ hs) ((T2_disc _).trans hRd) ?_
      have hneg : (act Q a b c d).2.1 < 0 := by omega
      show (0 : ℤ) < -(act Q a b c d).2.1
      omega
  · rw [toForm_ofForm]
    by_cases hb : 0 < (act Q a b c d).2.1
    · left
      have e : rep (act Q a b c d) = act Q a b c d := by simp [rep, hb]
      exact ⟨a, b, c, d, hdet, e⟩
    · right
      have e : rep (act Q a b c d) = iota (act Q a b c d) := by simp [rep, hb]
      refine ⟨d, c, b, a, by linear_combination hdet, ?_⟩
      rw [e, iota_act]

end PhaseI

/-! ## Fase J: el espejo en el `Φ`-ciclo y positividad del periodo -/

/-- El espejo `ι Q_t` está en el `Φ`-ciclo de `Q_t` si y solo si `ι Q_t ∼ Q_t` (`Θ𝒜 = 𝒜`). -/
theorem mirror_on_cycle_iff (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) :
    (∃ j : ℕ, phi^[j] (toForm t) = iota (toForm t)) ↔
      ∃ a b c d : ℤ, a * d - b * c = 1 ∧ iota (toForm t) = act (toForm t) a b c d := by
  have _ := h4
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨a, b, c, d, hdet, he⟩ := phi_iter_equiv (toForm t) j
    exact ⟨a, b, c, d, hdet, hj.symm.trans he⟩
  · intro h
    exact C3 hn' (toForm t) (iota (toForm t)) hs hd (T2_simple _ hs)
      ((T2_disc _).trans hd) h

/-- Variante con `[-A, B, -C]`: el espejo está en el `Φ`-ciclo si y solo si `Q_t ∼ [-A, B, -C]`. -/
theorem mirror_on_cycle_iff_neg (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) :
    (∃ j : ℕ, phi^[j] (toForm t) = iota (toForm t)) ↔
      ∃ a b c d : ℤ, a * d - b * c = 1 ∧
        toForm t = act (-(toForm t).1, (toForm t).2.1, -(toForm t).2.2) a b c d := by
  rw [mirror_on_cycle_iff n hn h4 t ht, iota_equiv_iff (toForm t) (toForm t)]
  exact equiv_iota_neg (toForm t) (toForm t)

/-- El `Φ`-periodo mínimo de `Q_t` es positivo. -/
theorem phi_period_pos (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1)
    (t : ℤ × ℤ × ℤ) (ht : InS n t) : 0 < Function.minimalPeriod phi (toForm t) := by
  have _ := h4
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
  obtain ⟨N, hNpos, hN⟩ := phi_periodic hn' (toForm t) hs hd
  exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨N, hNpos, hN⟩

/-! ## Fase K: Lema 1 (`lem:dict`, diccionario)

`Σ(n) = {Q | simple Q ∧ disc Q = n}`, `Σ⁺(n) = {Q ∈ Σ(n) | B > 0}`.  Las igualdades
`ofForm (toForm t) = t` y `toForm (ofForm Q) = Q` son `WindmillFarey.ofForm_toForm` y
`WindmillFarey.toForm_ofForm`. -/

/-- `Q_t` está en `Σ⁺(n)` para `t ∈ S(n)`. -/
theorem dict_toForm (n : ℤ) (t : ℤ × ℤ × ℤ) (ht : InS n t) :
    simple (toForm t) ∧ disc (toForm t) = n ∧ 0 < (toForm t).2.1 :=
  toForm_props n t ht

/-- La inversa `[A, B, C] ↦ (B, A, -C)` lleva `Σ⁺(n)` en `S(n)`. -/
theorem dict_ofForm (n : ℤ) (S : ℤ × ℤ × ℤ) (hs : simple S) (hd : disc S = n)
    (hb : 0 < S.2.1) : InS n (ofForm S) :=
  InS_ofForm n S hs hd hb

/-- `t ↦ Q_t` es una biyección de `S(n)` sobre `Σ⁺(n)`. -/
theorem dict_bij (n : ℤ) :
    Set.BijOn toForm {t : ℤ × ℤ × ℤ | InS n t}
      {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n ∧ 0 < Q.2.1} := by
  refine ⟨fun t ht => dict_toForm n t ht, ?_, ?_⟩
  · intro a _ b _ h
    have h2 := congrArg ofForm h
    rwa [ofForm_toForm, ofForm_toForm] at h2
  · intro Q hQ
    obtain ⟨hs, hd, hb⟩ := hQ
    exact ⟨ofForm Q, dict_ofForm n Q hs hd hb, toForm_ofForm Q⟩

/-- `ι` conserva `Σ(n)` y es una involución. -/
theorem dict_iota_maps (n : ℤ) (Q : ℤ × ℤ × ℤ) (hs : simple Q) (hd : disc Q = n) :
    simple (iota Q) ∧ disc (iota Q) = n ∧ iota (iota Q) = Q :=
  ⟨T2_simple Q hs, (T2_disc Q).trans hd, T2_invol Q⟩

/-- `ι` no tiene puntos fijos en `Σ(n)` (`B ≠ 0` porque `n ≡ 1 mod 4`). -/
theorem dict_iota_no_fixed (n : ℤ) (h4 : n % 4 = 1) (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) :
    iota Q ≠ Q :=
  T2_ne Q (B_ne_zero n h4 Q hd)

/-- `Σ(n) = Σ⁺(n) ⊔ ι Σ⁺(n)` (unión disjunta). -/
theorem dict_split (n : ℤ) (h4 : n % 4 = 1) :
    {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n} =
      {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n ∧ 0 < Q.2.1} ∪
        iota '' {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n ∧ 0 < Q.2.1} ∧
    Disjoint {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n ∧ 0 < Q.2.1}
      (iota '' {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n ∧ 0 < Q.2.1}) := by
  constructor
  · ext Q
    constructor
    · rintro ⟨hs, hd⟩
      by_cases hb : 0 < Q.2.1
      · exact Or.inl ⟨hs, hd, hb⟩
      · right
        have hB := B_ne_zero n h4 Q hd
        refine ⟨iota Q, ⟨T2_simple Q hs, (T2_disc Q).trans hd, ?_⟩, T2_invol Q⟩
        show (0 : ℤ) < -Q.2.1
        omega
    · rintro (⟨hs, hd, hb⟩ | ⟨P, ⟨hs, hd, hb⟩, rfl⟩)
      · exact ⟨hs, hd⟩
      · exact ⟨T2_simple P hs, (T2_disc P).trans hd⟩
  · rw [Set.disjoint_left]
    rintro Q ⟨_, _, hb⟩ ⟨P, ⟨_, _, hP⟩, rfl⟩
    have h2 : (iota P).2.1 = -P.2.1 := rfl
    omega

/-- `A + B + C ≠ 0` para toda forma de discriminante no cuadrado. -/
theorem dict_sum_ne (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) :
    Q.1 + Q.2.1 + Q.2.2 ≠ 0 := by
  intro h0
  exact hn (Q.1 - Q.2.2) ((disc_of_sum_zero h0).symm.trans hd)

end WindmillBridge

#print axioms WindmillBridge.dict_toForm
#print axioms WindmillBridge.dict_ofForm
#print axioms WindmillBridge.dict_bij
#print axioms WindmillBridge.dict_iota_maps
#print axioms WindmillBridge.dict_iota_no_fixed
#print axioms WindmillBridge.dict_split
#print axioms WindmillBridge.dict_sum_ne
#print axioms WindmillBridge.mirror_on_cycle_iff
#print axioms WindmillBridge.mirror_on_cycle_iff_neg
#print axioms WindmillBridge.phi_period_pos
#print axioms WindmillBridge.exists_simple_equiv
#print axioms WindmillBridge.exists_InS_equiv
#print axioms WindmillBridge.cor_special_fixed
#print axioms WindmillBridge.cor_special_full
#print axioms WindmillBridge.thm_main_orbit
#print axioms WindmillBridge.thm_main_orbit_neg
#print axioms WindmillBridge.cor_special_orbit
#print axioms WindmillBridge.G_lengths_same
#print axioms WindmillBridge.G_lengths_half
