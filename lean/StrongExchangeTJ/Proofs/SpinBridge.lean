-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All
public import StrongExchangeTJ.Proofs.AndersonAndDimer
public import StrongExchangeTJ.Proofs.SpinDefs
public import StrongExchangeTJ.Proofs.GroundStates

/-! # Fock-to-Spin Equivalence, Sector Decomposition, and Hopping Bounds -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

lemma piLp_sum_apply {α ι : Type*} [Fintype α] (s : Finset ι)
    (f : ι → EuclideanSpace ℂ α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  interval_cases n
  · left; rfl
  · right; rfl

section SiteGroupedJW

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Because `(x, 0)` and `(x, 1)` are adjacent in `orbIdx`, any orbital at a site `k.1 ≠ x`
has the same Jordan--Wigner sign relative to `(x, σ)` and `(x, τ)`. -/
lemma orbSign_site_eq {k : V × Fin 2} {x : V} (hk : k.1 ≠ x) (σ τ : Fin 2) :
    orbSign k (x, σ) = orbSign k (x, τ) := by
  unfold orbSign orbIdx
  have hne : (Fintype.equivFin V k.1 : ℕ) ≠ (Fintype.equivFin V x : ℕ) := by
    intro h
    exact hk ((Fintype.equivFin V).injective (Fin.ext h))
  have hiff : 2 * (Fintype.equivFin V k.1 : ℕ) + (k.2 : ℕ) <
      2 * (Fintype.equivFin V x : ℕ) + (σ : ℕ) ↔
      2 * (Fintype.equivFin V k.1 : ℕ) + (k.2 : ℕ) <
      2 * (Fintype.equivFin V x : ℕ) + (τ : ℕ) := by
    omega
  simp [hiff]

lemma jwSign_sq (i : V × Fin 2) (C : Finset (V × Fin 2)) :
    (jwSign i C : ℂ) * (jwSign i C : ℂ) = 1 := by
  have h1 : jwSign i C * jwSign i C = 1 := by
    unfold jwSign
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    unfold orbSign
    split_ifs <;> norm_num
  exact_mod_cast h1

lemma norm_jwSign (i : V × Fin 2) (C : Finset (V × Fin 2)) :
    ‖(jwSign i C : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold jwSign
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  unfold orbSign
  split_ifs <;> norm_num

lemma noDouble_other_spin_not_mem {C : Finset (V × Fin 2)} (hnd : NoDouble C)
    {x : V} {σ τ : Fin 2} (hmem : (x, σ) ∈ C) (hne : σ ≠ τ) :
    (x, τ) ∉ C := by
  rcases fin2_cases σ with rfl | rfl <;> rcases fin2_cases τ with rfl | rfl
  · exact absurd rfl hne
  · intro h1; exact hnd x ⟨hmem, h1⟩
  · intro h0; exact hnd x ⟨h0, hmem⟩
  · exact absurd rfl hne

lemma noDouble_card_eq_occSites {C : Finset (V × Fin 2)} (hnd : NoDouble C) :
    C.card = (occSites C).card := by
  unfold occSites
  symm
  refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
  ext
  · exact hpq
  · by_contra hne
    have hne' : p.2 ≠ q.2 := fun h => hne (congrArg Fin.val h)
    have hq' : (p.1, q.2) ∈ C := by
      have : (p.1, q.2) = q := Prod.ext hpq rfl
      rwa [this]
    exact noDouble_other_spin_not_mem hnd hp hne' hq'

lemma jwSign_erase_site_eq {C : Finset (V × Fin 2)} (hnd : NoDouble C)
    {x : V} (σ τ : Fin 2) (hmem : (x, σ) ∈ C) :
    jwSign (x, τ) (C.erase (x, σ)) = jwSign (x, σ) (C.erase (x, σ)) := by
  unfold jwSign
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_erase] at hk
  have hkx : k.1 ≠ x := by
    intro heq
    have hks : k.2 ≠ σ := fun hs => hk.1 (Prod.ext heq hs)
    have hk' : (x, k.2) ∈ C := by
      have : (x, k.2) = k := Prod.ext heq.symm rfl
      rw [this]
      exact hk.2
    exact noDouble_other_spin_not_mem hnd hmem hks.symm hk'
  exact orbSign_site_eq hkx τ σ

/-- Action of `c†_{xσ} c_{xτ}` on a no-double-occupancy configuration `C`: no Jordan--Wigner sign. -/
lemma create_annihilate_same_site_apply {C : Finset (V × Fin 2)} (hnd : NoDouble C)
    (x : V) (σ τ : Fin 2) (ψ : Fock (V × Fin 2)) :
    ((create (x, σ) * annihilate (x, τ)) ψ) C =
      if (x, σ) ∈ C then ψ (insert (x, τ) (C.erase (x, σ))) else 0 := by
  change (create (x, σ) (annihilate (x, τ) ψ)) C = _
  dsimp only [create, annihilate, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  split_ifs with h1 h2
  · exfalso
    rw [Finset.mem_erase] at h2
    exact noDouble_other_spin_not_mem hnd h1 (fun h => h2.1 (congrArg (x, ·) h.symm)) h2.2
  · rw [← mul_assoc, jwSign_erase_site_eq hnd σ τ h1, jwSign_sq, one_mul]
  · rfl

lemma siteNumber_apply_of_noDouble {C : Finset (V × Fin 2)} (hnd : NoDouble C)
    (x : V) (ψ : Fock (V × Fin 2)) :
    (siteNumber x ψ) C = if x ∈ occSites C then ψ C else 0 := by
  unfold siteNumber
  rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply, Fin.sum_univ_two]
  rw [create_annihilate_same_site_apply hnd x 0 0 ψ,
    create_annihilate_same_site_apply hnd x 1 1 ψ]
  by_cases h0 : (x, (0 : Fin 2)) ∈ C
  · have h1 : (x, (1 : Fin 2)) ∉ C := noDouble_other_spin_not_mem hnd h0 (by decide)
    have hx : x ∈ occSites C := Finset.mem_image.mpr ⟨(x, 0), h0, rfl⟩
    simp [h0, h1, hx, Finset.insert_erase h0]
  · by_cases h1 : (x, (1 : Fin 2)) ∈ C
    · have hx : x ∈ occSites C := Finset.mem_image.mpr ⟨(x, 1), h1, rfl⟩
      simp [h0, h1, hx, Finset.insert_erase h1]
    · have hx : x ∉ occSites C := by
        intro hmem
        obtain ⟨⟨y, s⟩, hys, hyx⟩ := Finset.mem_image.mp hmem
        dsimp only at hyx
        subst hyx
        rcases fin2_cases s with rfl | rfl
        · exact h0 hys
        · exact h1 hys
      simp [h0, h1, hx]

lemma noDouble_insert_erase_same_site {C : Finset (V × Fin 2)} (hnd : NoDouble C)
    {x : V} {σ τ : Fin 2} (hmem : (x, σ) ∈ C) :
    NoDouble (insert (x, τ) (C.erase (x, σ))) ∧
      occSites (insert (x, τ) (C.erase (x, σ))) = occSites C := by
  constructor
  · intro y ⟨hy0, hy1⟩
    simp only [Finset.mem_insert, Finset.mem_erase] at hy0 hy1
    by_cases hyx : y = x
    · subst hyx
      rcases hy0 with h0 | ⟨h0ne, h0c⟩ <;> rcases hy1 with h1 | ⟨h1ne, h1c⟩
      · have hEq : (0 : Fin 2) = 1 := (congrArg Prod.snd h0).trans (congrArg Prod.snd h1).symm
        exact absurd hEq (by decide)
      · exact noDouble_other_spin_not_mem hnd hmem (fun h => h1ne (congrArg (y, ·) h.symm)) h1c
      · exact noDouble_other_spin_not_mem hnd hmem (fun h => h0ne (congrArg (y, ·) h.symm)) h0c
      · exact hnd y ⟨h0c, h1c⟩
    · rcases hy0 with h0 | ⟨_, h0c⟩
      · exact hyx (congrArg Prod.fst h0)
      · rcases hy1 with h1 | ⟨_, h1c⟩
        · exact hyx (congrArg Prod.fst h1)
        · exact hnd y ⟨h0c, h1c⟩
  · ext y
    simp only [occSites, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨p, rfl | ⟨_, hp⟩, rfl⟩
      · exact ⟨(x, σ), hmem, rfl⟩
      · exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      by_cases hp1 : p = (x, σ)
      · subst hp1; exact ⟨(x, τ), Or.inl rfl, rfl⟩
      · exact ⟨p, Or.inr ⟨hp1, hp⟩, rfl⟩

lemma spinOp_apply_of_noDouble {C : Finset (V × Fin 2)} (hnd : NoDouble C)
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) :
    (spinOp a x ψ) C =
      ∑ σ : Fin 2, ∑ τ : Fin 2,
        if (x, σ) ∈ C then (pauli a σ τ / 2) * ψ (insert (x, τ) (C.erase (x, σ))) else 0 := by
  unfold spinOp
  rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    create_annihilate_same_site_apply hnd x σ τ ψ]
  split_ifs <;> ring

end SiteGroupedJW

section FockSpinEquivalence

variable {d L : ℕ} [NeZero L]

/-- Fock configuration associated to a spin configuration `σ : S → Fin 2`. -/
def cfgOfSpin (S : Finset (Site d L)) (σ : S → Fin 2) : Finset (Site d L × Fin 2) :=
  S.attach.image fun x => (x.1, σ x)

/-- Spin configuration extracted from a Fock configuration `C`. -/
def spinOfCfg (S : Finset (Site d L)) (C : Finset (Site d L × Fin 2)) (x : S) : Fin 2 :=
  if (x.1, (0 : Fin 2)) ∈ C then 0 else 1

lemma mem_cfgOfSpin_iff (S : Finset (Site d L)) (σ : S → Fin 2) (x : Site d L) (s : Fin 2) :
    (x, s) ∈ cfgOfSpin S σ ↔ ∃ hx : x ∈ S, σ ⟨x, hx⟩ = s := by
  simp only [cfgOfSpin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨y, hy, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma cfgOfSpin_noDouble (S : Finset (Site d L)) (σ : S → Fin 2) :
    NoDouble (cfgOfSpin S σ) := by
  intro x ⟨h0, h1⟩
  rw [mem_cfgOfSpin_iff] at h0 h1
  obtain ⟨hx, hσ0⟩ := h0
  obtain ⟨_, hσ1⟩ := h1
  exact absurd (hσ0.symm.trans hσ1) (by decide)

lemma cfgOfSpin_occSites (S : Finset (Site d L)) (σ : S → Fin 2) :
    occSites (cfgOfSpin S σ) = S := by
  ext x
  simp only [occSites, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, s⟩, hmem, rfl⟩
    exact ((mem_cfgOfSpin_iff S σ y s).mp hmem).1
  · intro hx
    exact ⟨(x, σ ⟨x, hx⟩), (mem_cfgOfSpin_iff S σ x _).mpr ⟨hx, rfl⟩, rfl⟩

lemma spinOfCfg_cfgOfSpin (S : Finset (Site d L)) (σ : S → Fin 2) :
    spinOfCfg S (cfgOfSpin S σ) = σ := by
  ext x
  unfold spinOfCfg
  split_ifs with h
  · rw [mem_cfgOfSpin_iff] at h
    obtain ⟨_, hσ⟩ := h
    rw [hσ]
  · rw [mem_cfgOfSpin_iff] at h
    rcases fin2_cases (σ x) with h0 | h1
    · exfalso; exact h ⟨x.2, h0⟩
    · rw [h1]

lemma cfgOfSpin_spinOfCfg {S : Finset (Site d L)} {C : Finset (Site d L × Fin 2)}
    (hnd : NoDouble C) (hocc : occSites C = S) :
    cfgOfSpin S (spinOfCfg S C) = C := by
  ext ⟨x, s⟩
  rw [mem_cfgOfSpin_iff]
  constructor
  · rintro ⟨hx, hs⟩
    unfold spinOfCfg at hs
    split_ifs at hs with h0
    · subst hs; exact h0
    · subst hs
      have hx' : x ∈ occSites C := hocc ▸ hx
      obtain ⟨⟨y, t⟩, hyt, hyx⟩ := Finset.mem_image.mp hx'
      dsimp only at hyx; subst hyx
      rcases fin2_cases t with rfl | rfl
      · exact absurd hyt h0
      · exact hyt
  · intro hmem
    have hx : x ∈ S := hocc ▸ Finset.mem_image.mpr ⟨(x, s), hmem, rfl⟩
    refine ⟨hx, ?_⟩
    unfold spinOfCfg
    rcases fin2_cases s with rfl | rfl
    · simp [hmem]
    · have h0 : (x, (0 : Fin 2)) ∉ C := noDouble_other_spin_not_mem hnd hmem (by decide)
      simp [h0]

lemma cfgOfSpin_update (S : Finset (Site d L)) (σ : S → Fin 2) (x : S) (τ : Fin 2) :
    insert (x.1, τ) ((cfgOfSpin S σ).erase (x.1, σ x)) = cfgOfSpin S (Function.update σ x τ) := by
  ext ⟨y, s⟩
  simp only [Finset.mem_insert, Finset.mem_erase, mem_cfgOfSpin_iff]
  constructor
  · rintro (hEq | ⟨hne, hy, rfl⟩)
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨x.2, by simp⟩
    · refine ⟨hy, ?_⟩
      have hyx : (⟨y, hy⟩ : S) ≠ x := fun h => hne (by cases h; rfl)
      simp [Function.update_of_ne hyx]
  · rintro ⟨hy, rfl⟩
    by_cases hyx : (⟨y, hy⟩ : S) = x
    · cases hyx
      exact Or.inl (by simp)
    · refine Or.inr ⟨?_, hy, by simp [Function.update_of_ne hyx]⟩
      intro hEq
      exact hyx (Subtype.ext (congrArg Prod.fst hEq))

/-- Isometric embedding `SpinVec S →ₗ[ℂ] Fock (Site d L × Fin 2)` onto `fixedSiteSector d L S`. -/
def spinToFock (S : Finset (Site d L)) : SpinVec S →ₗ[ℂ] Fock (Site d L × Fin 2) where
  toFun φ := WithLp.toLp 2 fun C =>
    if NoDouble C ∧ occSites C = S then φ (spinOfCfg S C) else 0
  map_add' φ ψ := PiLp.ext fun C => by
    dsimp only [PiLp.toLp_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' z φ := PiLp.ext fun C => by
    dsimp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Restriction `Fock (Site d L × Fin 2) →ₗ[ℂ] SpinVec S`. -/
def fockToSpin (S : Finset (Site d L)) : Fock (Site d L × Fin 2) →ₗ[ℂ] SpinVec S where
  toFun ψ := WithLp.toLp 2 fun σ => ψ (cfgOfSpin S σ)
  map_add' _ _ := PiLp.ext fun _ => rfl
  map_smul' _ _ := PiLp.ext fun _ => rfl

lemma spinToFock_mem (S : Finset (Site d L)) (φ : SpinVec S) :
    spinToFock S φ ∈ fixedSiteSector d L S := by
  intro C hC
  simp [spinToFock, hC]

lemma spinToFock_cfgOfSpin (S : Finset (Site d L)) (φ : SpinVec S) (σ : S → Fin 2) :
    spinToFock S φ (cfgOfSpin S σ) = φ σ := by
  simp [spinToFock, cfgOfSpin_noDouble, cfgOfSpin_occSites, spinOfCfg_cfgOfSpin]

lemma spinToFock_fockToSpin {S : Finset (Site d L)} {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ fixedSiteSector d L S) :
    spinToFock S (fockToSpin S ψ) = ψ := by
  ext C
  dsimp only [spinToFock, fockToSpin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  split_ifs with h
  · rw [cfgOfSpin_spinOfCfg h.1 h.2]
  · exact (hψ C h).symm

lemma spinToFock_inner (S : Finset (Site d L)) (φ₁ φ₂ : SpinVec S) :
    ⟪spinToFock S φ₁, spinToFock S φ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  have hfilter : ∑ C : Finset (Site d L × Fin 2),
      spinToFock S φ₂ C * (starRingEnd ℂ) (spinToFock S φ₁ C) =
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Site d L × Fin 2) => NoDouble C ∧ occSites C = S),
        φ₂ (spinOfCfg S C) * (starRingEnd ℂ) (φ₁ (spinOfCfg S C)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    dsimp only [spinToFock, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs <;> simp
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun σ _ => cfgOfSpin S σ) ?_ ?_ ?_ ?_
  · intro σ _
    simp [cfgOfSpin_noDouble, cfgOfSpin_occSites]
  · intro σ₁ _ σ₂ _ hEq
    have := congrArg (spinOfCfg S) hEq
    simpa [spinOfCfg_cfgOfSpin] using this
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    exact ⟨spinOfCfg S C, Finset.mem_univ _, cfgOfSpin_spinOfCfg hC.1 hC.2⟩
  · intro σ _
    rw [spinOfCfg_cfgOfSpin]

lemma spinToFock_norm (S : Finset (Site d L)) (φ : SpinVec S) :
    ‖spinToFock S φ‖ = ‖φ‖ := by
  have h1 : ((‖spinToFock S φ‖ ^ 2 : ℝ) : ℂ) = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    have hL : ⟪spinToFock S φ, spinToFock S φ⟫_ℂ = ((‖spinToFock S φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have hR : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    rw [← hL, ← hR]
    exact spinToFock_inner S φ φ
  have h2 : ‖spinToFock S φ‖ ^ 2 = ‖φ‖ ^ 2 := Complex.ofReal_injective h1
  nlinarith [norm_nonneg (spinToFock S φ), norm_nonneg φ]

lemma spinOp_spinToFock_cfgOfSpin (S : Finset (Site d L)) (a : Fin 3) (x : Site d L)
    (φ : SpinVec S) (σ : S → Fin 2) :
    (spinOp a x (spinToFock S φ)) (cfgOfSpin S σ) =
      if hx : x ∈ S then
        ∑ τ : Fin 2, (pauli a (σ ⟨x, hx⟩) τ / 2) * φ (Function.update σ ⟨x, hx⟩ τ)
      else 0 := by
  rw [spinOp_apply_of_noDouble (cfgOfSpin_noDouble S σ)]
  split_ifs with hx
  · rw [Fin.sum_univ_two]
    have hmem : ∀ s : Fin 2, (x, s) ∈ cfgOfSpin S σ ↔ σ ⟨x, hx⟩ = s := fun s => by
      rw [mem_cfgOfSpin_iff]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
    have hupd : ∀ τ : Fin 2,
        (spinToFock S φ) (insert (x, τ) ((cfgOfSpin S σ).erase (x, σ ⟨x, hx⟩))) =
        φ (Function.update σ ⟨x, hx⟩ τ) := fun τ => by
      have := cfgOfSpin_update S σ ⟨x, hx⟩ τ
      dsimp only at this
      rw [this, spinToFock_cfgOfSpin]
    rcases fin2_cases (σ ⟨x, hx⟩) with hσ | hσ
    · simp only [hmem, hσ, ↓reduceIte, zero_ne_one, Fin.sum_univ_two, add_zero]
      rw [← hσ, hupd (σ ⟨x, hx⟩), hupd 1]
    · simp only [hmem, hσ, ↓reduceIte, one_ne_zero, Fin.sum_univ_two, zero_add]
      rw [← hσ, hupd 0, hupd (σ ⟨x, hx⟩)]
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun τ _ => ?_
    have hnot : (x, s) ∉ cfgOfSpin S σ := fun h => hx ((mem_cfgOfSpin_iff S σ x s).mp h).1
    simp [hnot]

lemma spinOp_preserves_fixedSiteSector (S : Finset (Site d L)) (a : Fin 3) (x : Site d L)
    (ψ : Fock (Site d L × Fin 2)) (hψ : ψ ∈ fixedSiteSector d L S) :
    spinOp a x ψ ∈ fixedSiteSector d L S := by
  intro C hC
  by_cases hnd : NoDouble C
  · rw [spinOp_apply_of_noDouble hnd]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
    split_ifs with hmem
    · have h1 := noDouble_insert_erase_same_site hnd (τ := τ) hmem
      have hnot : ¬(NoDouble (insert (x, τ) (C.erase (x, σ))) ∧
          occSites (insert (x, τ) (C.erase (x, σ))) = S) := fun h => hC ⟨hnd, h1.2 ▸ h.2⟩
      rw [hψ _ hnot, mul_zero]
    · rfl
  · unfold spinOp
    rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    change (pauli a σ τ / 2) * (create (x, σ) (annihilate (x, τ) ψ)) C = 0
    dsimp only [create, annihilate, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with h1 h2
    · simp
    · have hnd' : ¬NoDouble (insert (x, τ) (C.erase (x, σ))) := by
        intro hgood
        apply hnd
        intro y ⟨hy0, hy1⟩
        by_cases hyx : y = x
        · subst hyx
          apply h2
          rw [Finset.mem_erase]
          have h01 : (y, (0 : Fin 2)) ≠ (y, (1 : Fin 2)) := fun h => by
            have h' : (0 : Fin 2) = 1 := congrArg Prod.snd h
            exact absurd h' (by decide)
          have h10 : (y, (1 : Fin 2)) ≠ (y, (0 : Fin 2)) := h01.symm
          rcases fin2_cases σ with rfl | rfl <;> rcases fin2_cases τ with rfl | rfl
          · exact absurd (hgood y ⟨Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h10, hy1⟩)⟩) id
          · exact ⟨h10, hy1⟩
          · exact ⟨h01, hy0⟩
          · exact absurd (hgood y ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h01, hy0⟩),
              Finset.mem_insert_self _ _⟩) id
        · exact hgood y ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hyx (congrArg Prod.fst h), hy0⟩),
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hyx (congrArg Prod.fst h), hy1⟩)⟩
      rw [hψ _ (fun h => hnd' h.1), mul_zero, mul_zero, mul_zero]
    · simp

lemma siteNumber_preserves_fixedSiteSector (S : Finset (Site d L)) (x : Site d L)
    (ψ : Fock (Site d L × Fin 2)) (hψ : ψ ∈ fixedSiteSector d L S) :
    siteNumber x ψ ∈ fixedSiteSector d L S := by
  intro C hC
  by_cases hnd : NoDouble C
  · rw [siteNumber_apply_of_noDouble hnd]
    split_ifs
    · exact hψ C hC
    · rfl
  · unfold siteNumber
    rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    change (create (x, σ) (annihilate (x, σ) ψ)) C = 0
    dsimp only [create, annihilate, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with h1 h2
    · simp
    · rw [Finset.insert_erase h1, hψ C hC, mul_zero, mul_zero]
    · rfl

lemma singletOp_preserves_fixedSiteSector (S : Finset (Site d L)) (x y : Site d L)
    (ψ : Fock (Site d L × Fin 2)) (hψ : ψ ∈ fixedSiteSector d L S) :
    singletOp x y ψ ∈ fixedSiteSector d L S := by
  unfold singletOp
  refine Submodule.sub_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _
      (siteNumber_preserves_fixedSiteSector S x _ (siteNumber_preserves_fixedSiteSector S y ψ hψ))
  · rw [LinearMap.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact spinOp_preserves_fixedSiteSector S a x _ (spinOp_preserves_fixedSiteSector S a y ψ hψ)

lemma exchangeOp_preserves_fixedSiteSector (S : Finset (Site d L))
    (ψ : Fock (Site d L × Fin 2)) (hψ : ψ ∈ fixedSiteSector d L S) :
    exchangeOp d L ψ ∈ fixedSiteSector d L S := by
  unfold exchangeOp
  rw [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
  rw [LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun y _ => ?_
  split_ifs
  · exact singletOp_preserves_fixedSiteSector S x y ψ hψ
  · exact Submodule.zero_mem _

/-- Key algebraic identity: on `spinToFock S φ`, `singletOp x y` (`x ≠ y`) agrees exactly with
`spinSinglet` on `S` and vanishes if `x ∉ S` or `y ∉ S`. -/
lemma singletOp_spinToFock_cfgOfSpin (S : Finset (Site d L)) {x y : Site d L} (hxy : x ≠ y)
    (φ : SpinVec S) (σ : S → Fin 2) :
    (singletOp x y (spinToFock S φ)) (cfgOfSpin S σ) =
      if hx : x ∈ S then
        if hy : y ∈ S then (spinSinglet ⟨x, hx⟩ ⟨y, hy⟩ φ) σ else 0
      else 0 := by
  have hnd := cfgOfSpin_noDouble S σ
  have hocc := cfgOfSpin_occSites S σ
  unfold singletOp
  rw [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    Module.End.mul_apply, LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
  have hnum : (siteNumber x (siteNumber y (spinToFock S φ))) (cfgOfSpin S σ) =
      if x ∈ S ∧ y ∈ S then φ σ else 0 := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [hx, hy, siteNumber_apply_of_noDouble hnd, hocc, spinToFock_cfgOfSpin]
  have hspin : ∀ a : Fin 3, ((spinOp a x * spinOp a y) (spinToFock S φ)) (cfgOfSpin S σ) =
      if hx : x ∈ S then
        if hy : y ∈ S then
          ∑ τx : Fin 2, ∑ τy : Fin 2,
            (pauli a (σ ⟨x, hx⟩) τx / 2) * (pauli a (σ ⟨y, hy⟩) τy / 2) *
              φ (Function.update (Function.update σ ⟨x, hx⟩ τx) ⟨y, hy⟩ τy)
        else 0
      else 0 := by
    intro a
    rw [Module.End.mul_apply]
    have hmem_y : spinOp a y (spinToFock S φ) ∈ fixedSiteSector d L S :=
      spinOp_preserves_fixedSiteSector S a y _ (spinToFock_mem S φ)
    rw [← spinToFock_fockToSpin hmem_y, spinOp_spinToFock_cfgOfSpin]
    split_ifs with hx hy
    · refine Finset.sum_congr rfl fun τx _ => ?_
      change (pauli a (σ ⟨x, hx⟩) τx / 2) *
          (spinOp a y (spinToFock S φ)) (cfgOfSpin S (Function.update σ ⟨x, hx⟩ τx)) = _
      rw [spinOp_spinToFock_cfgOfSpin, dif_pos hy]
      have hne_sub : (⟨y, hy⟩ : S) ≠ ⟨x, hx⟩ := fun h => hxy (congrArg Subtype.val h).symm
      rw [Function.update_of_ne hne_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τy _ => ?_
      ring
    · refine Finset.sum_eq_zero fun τx _ => ?_
      change (pauli a (σ ⟨x, hx⟩) τx / 2) *
          (spinOp a y (spinToFock S φ)) (cfgOfSpin S (Function.update σ ⟨x, hx⟩ τx)) = 0
      rw [spinOp_spinToFock_cfgOfSpin, dif_neg hy, mul_zero]
    · rfl
  rw [hnum]
  simp_rw [hspin]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp only [hx, hy, and_self, ↓reduceIte, ↓reduceDIte, spinSinglet, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, swapSpin]
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_two, pauli, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.cons_val_fin_one]
      have hupd_x : ∀ (a : Fin 2), σ ⟨x, hx⟩ = a → Function.update σ ⟨x, hx⟩ a = σ :=
        fun a h => by rw [← h, Function.update_eq_self]
      have hupd_y : ∀ (a : Fin 2), σ ⟨y, hy⟩ = a → Function.update σ ⟨y, hy⟩ a = σ :=
        fun a h => by rw [← h, Function.update_eq_self]
      rcases fin2_cases (σ ⟨x, hx⟩) with hσx | hσx <;> rcases fin2_cases (σ ⟨y, hy⟩) with hσy | hσy
      · simp only [hσx, hσy, ↓reduceIte, hupd_x 0 hσx, hupd_y 0 hσy]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf; rw [Complex.I_sq]; ring
      · simp only [hσx, hσy, zero_ne_one, ↓reduceIte, hupd_x 0 hσx, hupd_y 1 hσy]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf; rw [Complex.I_sq]; ring
      · simp only [hσx, hσy, one_ne_zero, ↓reduceIte, hupd_x 1 hσx, hupd_y 0 hσy]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf; rw [Complex.I_sq]; ring
      · simp only [hσx, hσy, ↓reduceIte, hupd_x 1 hσx, hupd_y 1 hσy]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf; rw [Complex.I_sq]; ring
    · simp [hx, hy]
  · simp [hx]

/-- Exact unitary equivalence between `exchangeOp` on `fixedSiteSector S` and `spinExchangeOp S`. -/
lemma spinToFock_exchangeOp_inner (S : Finset (Site d L)) (φ : SpinVec S) :
    ⟪spinToFock S φ, exchangeOp d L (spinToFock S φ)⟫_ℂ = ⟪φ, spinExchangeOp d L S φ⟫_ℂ := by
  have hmem : exchangeOp d L (spinToFock S φ) ∈ fixedSiteSector d L S :=
    exchangeOp_preserves_fixedSiteSector S _ (spinToFock_mem S φ)
  rw [← spinToFock_fockToSpin hmem, spinToFock_inner]
  congr 1
  ext σ
  change (exchangeOp d L (spinToFock S φ)) (cfgOfSpin S σ) = (spinExchangeOp d L S φ) σ
  unfold exchangeOp spinExchangeOp
  rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply,
    LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
  have hinnerL : ∀ x : Site d L,
      ((∑ y : Site d L, if (torusGraph d L).Adj x y then singletOp x y else 0)
        (spinToFock S φ)) (cfgOfSpin S σ) =
      ∑ y : Site d L, if (torusGraph d L).Adj x y then
        (singletOp x y (spinToFock S φ)) (cfgOfSpin S σ) else 0 := by
    intro x
    rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have hinnerR : ∀ x : S,
      ((∑ y : S, if (torusGraph d L).Adj x.1 y.1 then spinSinglet x y else 0) φ) σ =
      ∑ y : S, if (torusGraph d L).Adj x.1 y.1 then (spinSinglet x y φ) σ else 0 := by
    intro x
    rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  simp_rw [hinnerL, hinnerR]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hadj
      · rw [singletOp_spinToFock_cfgOfSpin S hadj.ne φ σ, dif_pos x.2, dif_pos y.2]
      · rfl
    · intro y _ hy
      split_ifs with hadj
      · rw [singletOp_spinToFock_cfgOfSpin S hadj.ne φ σ, dif_pos x.2, dif_neg hy]
      · rfl
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hadj
    · rw [singletOp_spinToFock_cfgOfSpin S hadj.ne φ σ, dif_neg hx]
    · rfl

/-- `exchangeMax d L S = spinExchangeMax d L S` for every `S ⊆ Λ`. -/
theorem exchangeMax_eq_spinExchangeMax (S : Finset (Site d L)) :
    exchangeMax d L S = spinExchangeMax d L S := by
  unfold exchangeMax groundEnergy spinExchangeMax
  have hset : {r : ℝ | ∃ ψ : Fock (Site d L × Fin 2),
      ψ ∈ fixedSiteSector d L S ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, (-exchangeOp d L) ψ⟫_ℂ).re} =
      (Neg.neg) '' {r : ℝ | ∃ φ : SpinVec S, ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re} := by
    ext r
    constructor
    · rintro ⟨ψ, hψK, hψn, rfl⟩
      let φ := fockToSpin S ψ
      have hφeq : spinToFock S φ = ψ := spinToFock_fockToSpin hψK
      refine ⟨(⟪φ, spinExchangeOp d L S φ⟫_ℂ).re, ⟨φ, ?_, rfl⟩, ?_⟩
      · rw [← spinToFock_norm S φ, hφeq, hψn]
      · rw [← spinToFock_exchangeOp_inner S φ, hφeq]
        simp
    · rintro ⟨s, ⟨φ, hφn, rfl⟩, rfl⟩
      refine ⟨spinToFock S φ, spinToFock_mem S φ, ?_, ?_⟩
      · rw [spinToFock_norm, hφn]
      · rw [← spinToFock_exchangeOp_inner S φ]
        simp
  have hneg : (Neg.neg) '' {r : ℝ | ∃ φ : SpinVec S, ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re} =
      -{r : ℝ | ∃ φ : SpinVec S, ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re} := by
    ext r; simp [Set.mem_neg]
  rw [hset, hneg, Real.sInf_neg, neg_neg]

end FockSpinEquivalence

section SectorDecompAndHopping

variable {d L : ℕ} [NeZero L]

/-- Orthogonal projection of `ψ` onto `fixedSiteSector d L S`. -/
def sectorProj (S : Finset (Site d L)) (ψ : Fock (Site d L × Fin 2)) :
    Fock (Site d L × Fin 2) :=
  WithLp.toLp 2 fun C => if NoDouble C ∧ occSites C = S then ψ C else 0

lemma sectorProj_mem (S : Finset (Site d L)) (ψ : Fock (Site d L × Fin 2)) :
    sectorProj S ψ ∈ fixedSiteSector d L S := by
  intro C hC; simp [sectorProj, hC]

lemma norm_sq_eq_sum_sectorProj {N_e : ℕ} {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ tjSector d L N_e) :
    ‖ψ‖ ^ 2 = ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
      ‖sectorProj S ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  have hinner : ∀ S : Finset (Site d L),
      ∑ C : Finset (Site d L × Fin 2), ‖sectorProj S ψ C‖ ^ 2 =
      ∑ C : Finset (Site d L × Fin 2), if NoDouble C ∧ occSites C = S then ‖ψ C‖ ^ 2 else 0 := by
    intro S
    refine Finset.sum_congr rfl fun C _ => ?_
    dsimp only [sectorProj, PiLp.toLp_apply]
    split_ifs <;> simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hnd : NoDouble C
  · by_cases hcard : C.card = N_e
    · have hocc_card : (occSites C).card = N_e := by
        rw [← noDouble_card_eq_occSites hnd, hcard]
      rw [Finset.sum_eq_single (occSites C)]
      · simp [hnd]
      · intro S _ hne; simp [hnd, Ne.symm hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hocc_card⟩)
    · have h0 : ψ C = 0 := hψ.2 C hcard
      simp [h0]
  · have h0 : ψ C = 0 := hψ.1 C hnd
    simp [h0, hnd]

lemma boundaryOp_inner_eq_sum_sectorProj {N_e : ℕ} {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ tjSector d L N_e) :
    (⟪ψ, boundaryOp d L ψ⟫_ℂ).re =
      ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
        (bondBoundary d L S : ℝ) * ‖sectorProj S ψ‖ ^ 2 := by
  rw [boundaryOp, diagOp_inner_re]
  simp_rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hnd : NoDouble C
  · by_cases hcard : C.card = N_e
    · have hocc_card : (occSites C).card = N_e := by
        rw [← noDouble_card_eq_occSites hnd, hcard]
      rw [Finset.sum_eq_single (occSites C)]
      · simp [sectorProj, hnd]
      · intro S _ hne; simp [sectorProj, hnd, Ne.symm hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hocc_card⟩)
    · have h0 : ψ C = 0 := hψ.2 C hcard
      simp [sectorProj, h0]
  · have h0 : ψ C = 0 := hψ.1 C hnd
    simp [sectorProj, h0, hnd]

lemma exchangeOp_inner_le_sum_sectorProj {N_e : ℕ} {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ tjSector d L N_e) :
    (⟪ψ, exchangeOp d L ψ⟫_ℂ).re ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
        exchangeMax d L S * ‖sectorProj S ψ‖ ^ 2 := by
  have hdecomp : ψ = ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
      sectorProj S ψ := by
    ext C
    rw [piLp_sum_apply]
    by_cases hnd : NoDouble C
    · by_cases hcard : C.card = N_e
      · have hocc_card : (occSites C).card = N_e := by
          rw [← noDouble_card_eq_occSites hnd, hcard]
        rw [Finset.sum_eq_single (occSites C)]
        · simp [sectorProj, hnd]
        · intro S _ hne; simp [sectorProj, hnd, Ne.symm hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hocc_card⟩)
      · have h0 : ψ C = 0 := hψ.2 C hcard
        rw [h0]
        symm
        exact Finset.sum_eq_zero fun S _ => by simp [sectorProj, h0]
    · have h0 : ψ C = 0 := hψ.1 C hnd
      rw [h0]
      symm
      exact Finset.sum_eq_zero fun S _ => by simp [sectorProj, hnd]
  have horth : ∀ S₁ S₂ : Finset (Site d L), S₁ ≠ S₂ →
      ⟪sectorProj S₁ ψ, exchangeOp d L (sectorProj S₂ ψ)⟫_ℂ = 0 := by
    intro S₁ S₂ hne
    have hmem2 := exchangeOp_preserves_fixedSiteSector S₂ _ (sectorProj_mem S₂ ψ)
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    by_cases h1 : NoDouble C ∧ occSites C = S₁
    · have h2 : ¬(NoDouble C ∧ occSites C = S₂) := fun h => hne (h1.2.symm.trans h.2)
      rw [hmem2 C h2, zero_mul]
    · simp [sectorProj, h1]
  have heq : (⟪ψ, exchangeOp d L ψ⟫_ℂ).re =
      ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
        (⟪sectorProj S ψ, exchangeOp d L (sectorProj S ψ)⟫_ℂ).re := by
    conv_lhs => rw [hdecomp]
    rw [map_sum, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [sum_inner, Complex.re_sum, Finset.sum_eq_single S₁]
    · intro S₂ _ hne
      rw [horth S₂ S₁ hne, Complex.zero_re]
    · intro hnot; exact absurd hS₁ hnot
  rw [heq]
  refine Finset.sum_le_sum fun S _ => ?_
  have hle := groundEnergy_mul_norm_sq_le (-exchangeOp d L) (fixedSiteSector d L S)
    (sectorProj S ψ) (sectorProj_mem S ψ)
  simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re] at hle
  unfold exchangeMax
  linarith

/-- Move a single electron from `x` to `y` in configuration `C` (preserving its spin). -/
def hopMove {V : Type*} [DecidableEq V] (x y : V) (C : Finset (V × Fin 2)) :
    Finset (V × Fin 2) :=
  if (x, (0 : Fin 2)) ∈ C then insert (y, (0 : Fin 2)) (C.erase (x, (0 : Fin 2)))
  else insert (y, (1 : Fin 2)) (C.erase (x, (1 : Fin 2)))

lemma hopMove_spec {V : Type*} [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    {C : Finset (V × Fin 2)} (hnd : NoDouble C) (hx : x ∈ occSites C) (hy : y ∉ occSites C) :
    NoDouble (hopMove x y C) ∧ y ∈ occSites (hopMove x y C) ∧ x ∉ occSites (hopMove x y C) ∧
      hopMove y x (hopMove x y C) = C := by
  have hy0 : (y, (0 : Fin 2)) ∉ C := fun h => hy (Finset.mem_image.mpr ⟨(y, 0), h, rfl⟩)
  have hy1 : (y, (1 : Fin 2)) ∉ C := fun h => hy (Finset.mem_image.mpr ⟨(y, 1), h, rfl⟩)
  have hex : ∃ σ : Fin 2, (x, σ) ∈ C := by
    obtain ⟨⟨z, σ⟩, hz, hzx⟩ := Finset.mem_image.mp hx
    dsimp only at hzx; subst hzx
    exact ⟨σ, hz⟩
  obtain ⟨σ, hσ⟩ := hex
  have hmove : hopMove x y C = insert (y, σ) (C.erase (x, σ)) := by
    unfold hopMove
    rcases fin2_cases σ with rfl | rfl
    · simp [hσ]
    · have h0 : (x, (0 : Fin 2)) ∉ C := noDouble_other_spin_not_mem hnd hσ (by decide)
      simp [h0]
  rw [hmove]
  have hnd' : NoDouble (insert (y, σ) (C.erase (x, σ))) := by
    intro z ⟨hz0, hz1⟩
    simp only [Finset.mem_insert, Finset.mem_erase] at hz0 hz1
    by_cases hzy : z = y
    · subst hzy
      rcases hz0 with h0 | ⟨_, h0c⟩ <;> rcases hz1 with h1 | ⟨_, h1c⟩
      · have hEq : (0 : Fin 2) = 1 := (congrArg Prod.snd h0).trans (congrArg Prod.snd h1).symm
        exact absurd hEq (by decide)
      · exact hy1 h1c
      · exact hy0 h0c
      · exact hy0 h0c
    · rcases hz0 with h0 | ⟨_, h0c⟩
      · exact hzy (congrArg Prod.fst h0)
      · rcases hz1 with h1 | ⟨_, h1c⟩
        · exact hzy (congrArg Prod.fst h1)
        · exact hnd z ⟨h0c, h1c⟩
  have hy' : y ∈ occSites (insert (y, σ) (C.erase (x, σ))) :=
    Finset.mem_image.mpr ⟨(y, σ), Finset.mem_insert_self _ _, rfl⟩
  have hx' : x ∉ occSites (insert (y, σ) (C.erase (x, σ))) := by
    intro hmem
    obtain ⟨⟨z, τ⟩, hzt, hzx⟩ := Finset.mem_image.mp hmem
    dsimp only at hzx; subst hzx
    simp only [Finset.mem_insert, Finset.mem_erase] at hzt
    rcases hzt with hEq | ⟨hne, hC⟩
    · exact hxy (congrArg Prod.fst hEq)
    · exact noDouble_other_spin_not_mem hnd hσ (fun h => hne (by subst h; rfl)) hC
  refine ⟨hnd', hy', hx', ?_⟩
  unfold hopMove
  rcases fin2_cases σ with rfl | rfl
  · have hmemy0 : (y, (0 : Fin 2)) ∈ insert (y, (0 : Fin 2)) (C.erase (x, (0 : Fin 2))) :=
      Finset.mem_insert_self _ _
    simp only [hmemy0, ↓reduceIte]
    have hnot : (y, (0 : Fin 2)) ∉ C.erase (x, (0 : Fin 2)) :=
      fun h => hy0 (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert hnot, Finset.insert_erase hσ]
  · have hnoty0 : (y, (0 : Fin 2)) ∉ insert (y, (1 : Fin 2)) (C.erase (x, (1 : Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      refine ⟨fun h => ?_, fun h => hy0 h.2⟩
      have : (0 : Fin 2) = 1 := congrArg Prod.snd h
      exact absurd this (by decide)
    simp only [hnoty0, ↓reduceIte]
    have hnot : (y, (1 : Fin 2)) ∉ C.erase (x, (1 : Fin 2)) :=
      fun h => hy1 (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert hnot, Finset.insert_erase hσ]

/-- Single-pair hopping bound on `projectedSpace`: for `x ≠ y` and `ψ ∈ projectedSpace`,
`‖⟪ψ, Π (∑_σ c†_{xσ} c_{yσ}) Π ψ⟫‖ ≤ (1/2) (∑_{x ∈ S, y ∉ S} ‖ψ C‖^2 + ∑_{y ∈ S, x ∉ S} ‖ψ C‖^2)`. -/
lemma single_hop_bound {V : Type*} [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    ‖⟪ψ, (projectionOp V * (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) *
        projectionOp V) ψ⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * (∑ C : Finset (V × Fin 2),
          if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0) +
      (1 / 2 : ℝ) * (∑ C : Finset (V × Fin 2),
          if NoDouble C ∧ y ∈ occSites C ∧ x ∉ occSites C then ‖ψ C‖ ^ 2 else 0) := by
  have hproj : projectionOp V ψ = ψ := by
    ext C
    dsimp only [projectionOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with h
    · rfl
    · exact (hψ C h).symm
  rw [Module.End.mul_apply, Module.End.mul_apply, hproj]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  have hterm : ∀ C : Finset (V × Fin 2),
      ‖(projectionOp V ((∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) ψ)) C *
          (starRingEnd ℂ) (ψ C)‖ ≤
      if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then
        (1 / 2 : ℝ) * (‖ψ C‖ ^ 2 + ‖ψ (hopMove x y C)‖ ^ 2)
      else 0 := by
    intro C
    dsimp only [projectionOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    by_cases hnd : NoDouble C
    · simp only [hnd, ↓reduceIte]
      rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
      by_cases hxyC : x ∈ occSites C ∧ y ∉ occSites C
      · simp only [hnd, hxyC, and_self, ↓reduceIte]
        obtain ⟨⟨z, σ⟩, hz, hzx⟩ := Finset.mem_image.mp hxyC.1
        dsimp only at hzx; subst hzx
        have hsum : (∑ s : Fin 2, ((create (z, s) * annihilate (y, s)) ψ) C) =
            ((create (z, σ) * annihilate (y, σ)) ψ) C := by
          rw [Finset.sum_eq_single σ]
          · intro s _ hsne
            have hnot : (z, s) ∉ C := noDouble_other_spin_not_mem hnd hz hsne.symm
            change (create (z, s) (annihilate (y, s) ψ)) C = 0
            simp [create, hnot]
          · intro h; exact absurd (Finset.mem_univ σ) h
        rw [hsum]
        have hnoty : (y, σ) ∉ C.erase (z, σ) := fun h =>
          hxyC.2 (Finset.mem_image.mpr ⟨(y, σ), Finset.mem_of_mem_erase h, rfl⟩)
        have hmove : insert (y, σ) (C.erase (z, σ)) = hopMove z y C := by
          unfold hopMove
          rcases fin2_cases σ with rfl | rfl
          · simp [hz]
          · have h0 : (z, (0 : Fin 2)) ∉ C := noDouble_other_spin_not_mem hnd hz (by decide)
            simp [h0]
        change ‖(create (z, σ) (annihilate (y, σ) ψ)) C * (starRingEnd ℂ) (ψ C)‖ ≤ _
        dsimp only [create, annihilate, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
        simp only [hz, ↓reduceIte, hnoty, hmove]
        rw [norm_mul, norm_mul, norm_mul, norm_jwSign, norm_jwSign, one_mul, one_mul,
          RCLike.norm_conj]
        simp only [true_and, not_false_eq_true, ↓reduceIte]
        have hsq : 0 ≤ (‖ψ (hopMove z y C)‖ - ‖ψ C‖) ^ 2 := sq_nonneg _
        nlinarith
      · simp only [hnd, hxyC, and_false, ↓reduceIte]
        have hzero : (∑ s : Fin 2, ((create (x, s) * annihilate (y, s)) ψ) C) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          change (create (x, s) (annihilate (y, s) ψ)) C = 0
          dsimp only [create, annihilate, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
          split_ifs with h1 h2
          · simp
          · by_cases hy : y ∈ occSites C
            · obtain ⟨⟨z, τ⟩, hzt, hzy⟩ := Finset.mem_image.mp hy
              dsimp only at hzy; subst hzy
              have hmem_erase : (z, τ) ∈ C.erase (x, s) :=
                Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Prod.fst h).symm, hzt⟩
              by_cases hτs : τ = s
              · subst hτs; exact absurd hmem_erase h2
              · have hnotnd : ¬NoDouble (insert (z, s) (C.erase (x, s))) := by
                  intro hgood
                  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases τ with rfl | rfl
                  · exact absurd rfl hτs
                  · exact hgood z ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hmem_erase⟩
                  · exact hgood z ⟨Finset.mem_insert_of_mem hmem_erase, Finset.mem_insert_self _ _⟩
                  · exact absurd rfl hτs
                rw [hψ _ hnotnd, mul_zero, mul_zero]
            · exact absurd ⟨Finset.mem_image.mpr ⟨(x, s), h1, rfl⟩, hy⟩ hxyC
          · rfl
        rw [hzero, zero_mul, norm_zero]
    · simp [hnd]
  calc ‖∑ C : Finset (V × Fin 2),
          (projectionOp V ((∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) ψ)) C *
            (starRingEnd ℂ) (ψ C)‖
      ≤ ∑ C : Finset (V × Fin 2),
          ‖(projectionOp V ((∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) ψ)) C *
            (starRingEnd ℂ) (ψ C)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ C : Finset (V × Fin 2),
          if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then
            (1 / 2 : ℝ) * (‖ψ C‖ ^ 2 + ‖ψ (hopMove x y C)‖ ^ 2)
          else 0 := Finset.sum_le_sum fun C _ => hterm C
    _ = (1 / 2 : ℝ) * (∑ C : Finset (V × Fin 2),
          if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0) +
        (1 / 2 : ℝ) * (∑ C : Finset (V × Fin 2),
          if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ (hopMove x y C)‖ ^ 2 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun C _ => ?_
        split_ifs <;> ring
    _ = _ := by
        congr 2
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun C _ => hopMove x y C) ?_ ?_ ?_ ?_
        · intro C hC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
          have hs := hopMove_spec hxy hC.1 hC.2.1 hC.2.2
          exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
        · intro C₁ hC₁ C₂ hC₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
          have h1 := (hopMove_spec hxy hC₁.1 hC₁.2.1 hC₁.2.2).2.2.2
          have h2 := (hopMove_spec hxy hC₂.1 hC₂.2.1 hC₂.2.2).2.2.2
          rw [← h1, ← h2, hEq]
        · intro D hD
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
          have hs := hopMove_spec hxy.symm hD.1 hD.2.1 hD.2.2
          exact ⟨hopMove y x D, by simp [hs.1, hs.2.1, hs.2.2.1], hs.2.2.2⟩
        · intro C _; rfl

/-- Nearest-neighbor hopping expectation bound on `projectedSpace`:
`|(⟪ψ, (-(t : ℂ) • (Π * hoppingOp * Π)) ψ⟫_ℂ).re| ≤ |t| * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re`. -/
theorem hoppingOp_bound (t : ℝ) {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ projectedSpace (Site d L)) :
    |((⟪ψ, (-(t : ℂ) • (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
        projectionOp (Site d L))) ψ⟫_ℂ).re)| ≤
      |t| * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re := by
  have h1 : (⟪ψ, (-(t : ℂ) • (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
      projectionOp (Site d L))) ψ⟫_ℂ).re =
      -t * (⟪ψ, (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
        projectionOp (Site d L)) ψ⟫_ℂ).re := by
    rw [LinearMap.smul_apply, inner_smul_right]
    simp [Complex.re_ofReal_mul]
  rw [h1, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  have hre : |(⟪ψ, (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
      projectionOp (Site d L)) ψ⟫_ℂ).re| ≤
      ‖⟪ψ, (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
        projectionOp (Site d L)) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
  refine hre.trans ?_
  have hexpand : projectionOp (Site d L) * hoppingOp (torusGraph d L) * projectionOp (Site d L) =
      ∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y then
          projectionOp (Site d L) * (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) *
            projectionOp (Site d L)
        else 0 := by
    unfold hoppingOp
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rfl
    · simp
  rw [hexpand]
  simp only [LinearMap.coe_sum, Finset.sum_apply, inner_sum]
  calc ‖∑ x : Site d L, ∑ y : Site d L,
          ⟪ψ, (if (torusGraph d L).Adj x y then
            projectionOp (Site d L) * (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) *
              projectionOp (Site d L) else 0) ψ⟫_ℂ‖
      ≤ ∑ x : Site d L, ∑ y : Site d L,
          ‖⟪ψ, (if (torusGraph d L).Adj x y then
            projectionOp (Site d L) * (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) *
              projectionOp (Site d L) else 0) ψ⟫_ℂ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y then
            (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ y ∈ occSites C ∧ x ∉ occSites C then ‖ψ C‖ ^ 2 else 0)
          else 0 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with hadj
        · exact single_hop_bound hadj.ne hψ
        · simp
    _ = ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y then
            ∑ C : Finset (Site d L × Fin 2),
              if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
          else 0 := by
        have hsplit : ∀ f g : Site d L → Site d L → ℝ,
            (∑ x : Site d L, ∑ y : Site d L, if (torusGraph d L).Adj x y then f x y + g x y else 0) =
            (∑ x : Site d L, ∑ y : Site d L, if (torusGraph d L).Adj x y then f x y else 0) +
            (∑ x : Site d L, ∑ y : Site d L, if (torusGraph d L).Adj x y then g x y else 0) := by
          intro f g
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        rw [hsplit]
        have hswap : (∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).Adj x y then
              (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ y ∈ occSites C ∧ x ∉ occSites C then ‖ψ C‖ ^ 2 else 0)
            else 0) =
            (∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).Adj x y then
              (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0)
            else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          have hsym : (torusGraph d L).Adj y x ↔ (torusGraph d L).Adj x y :=
            ⟨fun h => h.symm, fun h => h.symm⟩
          simp [hsym]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = (⟪ψ, boundaryOp d L ψ⟫_ℂ).re := by
        rw [boundaryOp, diagOp_inner_re]
        have hrew : ∀ C : Finset (Site d L × Fin 2),
            (∑ x : Site d L, ∑ y : Site d L,
              if (torusGraph d L).Adj x y then
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
              else 0) =
            (bondBoundary d L (occSites C) : ℝ) * ‖ψ C‖ ^ 2 := by
          intro C
          by_cases hnd : NoDouble C
          · have hcard : ((occSites C ×ˢ (occSites C)ᶜ).filter fun p => (torusGraph d L).Adj p.1 p.2).card =
                ∑ x : Site d L, ∑ y : Site d L,
                  if (torusGraph d L).Adj x y ∧ x ∈ occSites C ∧ y ∉ occSites C then (1 : ℕ) else 0 := by
              rw [Finset.card_filter, Finset.sum_product]
              rw [← Finset.sum_subset (Finset.subset_univ (occSites C))]
              · refine Finset.sum_congr rfl fun x hx => ?_
                rw [← Finset.sum_subset (Finset.subset_univ (occSites C)ᶜ)]
                · refine Finset.sum_congr rfl fun y hy => ?_
                  simp only [Finset.mem_compl] at hy
                  simp [hx, hy]
                · intro y _ hy
                  simp only [Finset.mem_compl, not_not] at hy
                  simp [hy]
              · intro x _ hx
                refine Finset.sum_eq_zero fun y _ => by simp [hx]
            unfold bondBoundary
            rw [hcard, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp_all
          · have h0 : ψ C = 0 := hψ C hnd
            simp [hnd, h0]
        have hcomm : (∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).Adj x y then
              ∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
            else 0) =
            ∑ C : Finset (Site d L × Fin 2), ∑ x : Site d L, ∑ y : Site d L,
              if (torusGraph d L).Adj x y then
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
              else 0 := by
          have h1 : ∀ x : Site d L, (∑ y : Site d L,
              if (torusGraph d L).Adj x y then
                ∑ C : Finset (Site d L × Fin 2),
                  if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
              else 0) =
              ∑ C : Finset (Site d L × Fin 2), ∑ y : Site d L,
                if (torusGraph d L).Adj x y then
                  if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
                else 0 := by
            intro x
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs
            · rfl
            · simp
          simp_rw [h1]
          rw [Finset.sum_comm]
        rw [hcomm]
        exact Finset.sum_congr rfl fun C _ => hrew C

/-- General finite-range complex Hermitian hopping bound on `projectedSpace`. -/
theorem generalHoppingOp_bound {r : ℕ} {t : ℝ} {tMat : Site d L → Site d L → ℂ}
    (hdist : ∀ x y, (r : ENat) < (torusGraph d L).edist x y → tMat x y = 0)
    (hamp : ∀ x y, ‖tMat x y‖ ≤ |t|)
    {C_dr : ℕ}
    (hcount : ∀ S : Finset (Site d L),
      ((S ×ˢ Sᶜ).filter fun p => (torusGraph d L).edist p.1 p.2 ≤ (r : ENat)).card ≤
        C_dr * bondBoundary d L S)
    {ψ : Fock (Site d L × Fin 2)} (hψ : ψ ∈ projectedSpace (Site d L)) :
    |((⟪ψ, (-(projectionOp (Site d L) * generalHoppingOp tMat *
        projectionOp (Site d L))) ψ⟫_ℂ).re)| ≤
      (C_dr : ℝ) * |t| * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re := by
  have h1 : |(⟪ψ, (-(projectionOp (Site d L) * generalHoppingOp tMat *
      projectionOp (Site d L))) ψ⟫_ℂ).re| ≤
      ‖⟪ψ, (projectionOp (Site d L) * generalHoppingOp tMat *
        projectionOp (Site d L)) ψ⟫_ℂ‖ := by
    simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, abs_neg]
    exact Complex.abs_re_le_norm _
  refine h1.trans ?_
  have hexpand : projectionOp (Site d L) * generalHoppingOp tMat * projectionOp (Site d L) =
      ∑ x : Site d L, ∑ y : Site d L,
        if x ≠ y then
          tMat x y • (projectionOp (Site d L) *
            (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) * projectionOp (Site d L))
        else 0 := by
    unfold generalHoppingOp
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · ext φ
      simp [Module.End.mul_apply, map_smul]
    · simp
  rw [hexpand]
  simp only [LinearMap.coe_sum, Finset.sum_apply, inner_sum]
  calc ‖∑ x : Site d L, ∑ y : Site d L,
          ⟪ψ, (if x ≠ y then
            tMat x y • (projectionOp (Site d L) *
              (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) * projectionOp (Site d L))
            else 0) ψ⟫_ℂ‖
      ≤ ∑ x : Site d L, ∑ y : Site d L,
          ‖⟪ψ, (if x ≠ y then
            tMat x y • (projectionOp (Site d L) *
              (∑ σ : Fin 2, create (x, σ) * annihilate (y, σ)) * projectionOp (Site d L))
            else 0) ψ⟫_ℂ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).edist x y ≤ (r : ENat) then
            |t| * ((1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0) +
              (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ y ∈ occSites C ∧ x ∉ occSites C then ‖ψ C‖ ^ 2 else 0))
          else 0 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases hxy : x ≠ y
        · by_cases hle : (torusGraph d L).edist x y ≤ (r : ENat)
          · rw [if_pos hxy, if_pos hle, LinearMap.smul_apply, inner_smul_right, norm_mul]
            exact mul_le_mul (hamp x y) (single_hop_bound hxy hψ) (norm_nonneg _) (abs_nonneg t)
          · have hgt : (r : ENat) < (torusGraph d L).edist x y := lt_of_not_ge hle
            rw [if_pos hxy, if_neg hle, hdist x y hgt, zero_smul, LinearMap.zero_apply,
              inner_zero_right, norm_zero]
        · rw [if_neg hxy, LinearMap.zero_apply, inner_zero_right, norm_zero]
          split_ifs
          · positivity
          · exact le_refl 0
    _ = |t| * ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).edist x y ≤ (r : ENat) then
            ∑ C : Finset (Site d L × Fin 2),
              if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
          else 0 := by
        have hswap : (∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).edist x y ≤ (r : ENat) then
              (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ y ∈ occSites C ∧ x ∉ occSites C then ‖ψ C‖ ^ 2 else 0)
            else 0) =
            (∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).edist x y ≤ (r : ENat) then
              (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0)
            else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [SimpleGraph.edist_comm]
        have hpull : (∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).edist x y ≤ (r : ENat) then
              |t| * ((1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                  if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0) +
                (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                  if NoDouble C ∧ y ∈ occSites C ∧ x ∉ occSites C then ‖ψ C‖ ^ 2 else 0))
            else 0) =
            |t| * ((∑ x : Site d L, ∑ y : Site d L,
              if (torusGraph d L).edist x y ≤ (r : ENat) then
                (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                  if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0)
              else 0) +
            (∑ x : Site d L, ∑ y : Site d L,
              if (torusGraph d L).edist x y ≤ (r : ENat) then
                (1 / 2 : ℝ) * (∑ C : Finset (Site d L × Fin 2),
                  if NoDouble C ∧ y ∈ occSites C ∧ x ∉ occSites C then ‖ψ C‖ ^ 2 else 0)
              else 0)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        rw [hpull, hswap]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ ≤ (C_dr : ℝ) * |t| * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re := by
        rw [boundaryOp, diagOp_inner_re, mul_comm (C_dr : ℝ) |t|, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        rw [Finset.mul_sum]
        have hcomm : (∑ x : Site d L, ∑ y : Site d L,
            if (torusGraph d L).edist x y ≤ (r : ENat) then
              ∑ C : Finset (Site d L × Fin 2),
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
            else 0) =
            ∑ C : Finset (Site d L × Fin 2), ∑ x : Site d L, ∑ y : Site d L,
              if (torusGraph d L).edist x y ≤ (r : ENat) then
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
              else 0 := by
          have h1 : ∀ x : Site d L, (∑ y : Site d L,
              if (torusGraph d L).edist x y ≤ (r : ENat) then
                ∑ C : Finset (Site d L × Fin 2),
                  if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
              else 0) =
              ∑ C : Finset (Site d L × Fin 2), ∑ y : Site d L,
                if (torusGraph d L).edist x y ≤ (r : ENat) then
                  if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
                else 0 := by
            intro x
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs
            · rfl
            · simp
          simp_rw [h1]
          rw [Finset.sum_comm]
        rw [hcomm]
        refine Finset.sum_le_sum fun C _ => ?_
        by_cases hnd : NoDouble C
        · have hcard : ((occSites C ×ˢ (occSites C)ᶜ).filter fun p =>
              (torusGraph d L).edist p.1 p.2 ≤ (r : ENat)).card =
              ∑ x : Site d L, ∑ y : Site d L,
                if (torusGraph d L).edist x y ≤ (r : ENat) ∧
                    x ∈ occSites C ∧ y ∉ occSites C then (1 : ℕ) else 0 := by
            rw [Finset.card_filter, Finset.sum_product]
            rw [← Finset.sum_subset (Finset.subset_univ (occSites C))]
            · refine Finset.sum_congr rfl fun x hx => ?_
              rw [← Finset.sum_subset (Finset.subset_univ (occSites C)ᶜ)]
              · refine Finset.sum_congr rfl fun y hy => ?_
                simp only [Finset.mem_compl] at hy
                simp [hx, hy]
              · intro y _ hy
                simp only [Finset.mem_compl, not_not] at hy
                simp [hy]
            · intro x _ hx
              refine Finset.sum_eq_zero fun y _ => by simp [hx]
          have heq : (∑ x : Site d L, ∑ y : Site d L,
              if (torusGraph d L).edist x y ≤ (r : ENat) then
                if NoDouble C ∧ x ∈ occSites C ∧ y ∉ occSites C then ‖ψ C‖ ^ 2 else 0
              else 0) =
              (((occSites C ×ˢ (occSites C)ᶜ).filter fun p =>
                (torusGraph d L).edist p.1 p.2 ≤ (r : ENat)).card : ℝ) * ‖ψ C‖ ^ 2 := by
            rw [hcard, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp_all
          rw [heq, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast hcount (occSites C)
        · have h0 : ψ C = 0 := hψ C hnd
          simp [hnd, h0]

/-- At full filling `N_e = L^d`, `tjSector d L (L^d) = fixedSiteSector d L Finset.univ`. -/
lemma tjSector_full_eq_fixedSiteSector :
    tjSector d L (L ^ d) = fixedSiteSector d L Finset.univ := by
  ext ψ
  constructor
  · intro hψ C hC
    by_cases hnd : NoDouble C
    · apply hψ.2 C
      intro hcard
      apply hC
      refine ⟨hnd, Finset.eq_univ_of_card _ ?_⟩
      rw [← noDouble_card_eq_occSites hnd, hcard]
      simp [Site, ZMod.card]
    · exact hψ.1 C hnd
  · intro hψ
    refine ⟨fun C hnd => hψ C (fun h => hnd h.1), fun C hcard => ?_⟩
    by_cases hnd : NoDouble C
    · apply hψ C
      intro ⟨_, hocc⟩
      apply hcard
      rw [noDouble_card_eq_occSites hnd, hocc]
      simp [Site, ZMod.card]
    · exact hψ C (fun h => hnd h.1)

/-- At full filling `N_e = L^d`, `aL d L = -tjEnergy d L t J (L^d) / (J * L^d)` for all `J > 0`
and all `t ∈ ℝ`. -/
theorem aL_eq_neg_tjEnergy (t J : ℝ) (hJ : 0 < J) :
    aL d L = -tjEnergy d L t J (L ^ d) / (J * ((L ^ d : ℕ) : ℝ)) := by
  have hNpos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne L))
  have hhop0 : ∀ ψ ∈ fixedSiteSector d L Finset.univ,
      (⟪ψ, (-(t : ℂ) • (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
        projectionOp (Site d L))) ψ⟫_ℂ).re = 0 := by
    intro ψ hψ
    have hproj : ψ ∈ projectedSpace (Site d L) := fun C hnd => hψ C (fun h => hnd h.1)
    have hb := hoppingOp_bound t hproj
    have hB0 : (⟪ψ, boundaryOp d L ψ⟫_ℂ).re = 0 := by
      rw [boundaryOp, diagOp_inner_re]
      refine Finset.sum_eq_zero fun C _ => ?_
      by_cases hC : NoDouble C ∧ occSites C = Finset.univ
      · rw [hC.2]
        simp [bondBoundary]
      · simp [hψ C hC]
    rw [hB0, mul_zero] at hb
    exact abs_nonpos_iff.mp hb
  have hE : tjEnergy d L t J (L ^ d) = -J * exchangeMax d L Finset.univ := by
    unfold tjEnergy exchangeMax
    rw [tjSector_full_eq_fixedSiteSector]
    have hval : ∀ ψ ∈ fixedSiteSector d L Finset.univ,
        (⟪ψ, tJHam d L t J ψ⟫_ℂ).re = J * (⟪ψ, (-exchangeOp d L) ψ⟫_ℂ).re := by
      intro ψ hψ
      unfold tJHam
      rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, hhop0 ψ hψ, zero_sub,
        LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul, LinearMap.neg_apply,
        inner_neg_right, Complex.neg_re]
      ring
    have hset : {r : ℝ | ∃ ψ : Fock (Site d L × Fin 2),
        ψ ∈ fixedSiteSector d L Finset.univ ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, tJHam d L t J ψ⟫_ℂ).re} =
        (fun s => J * s) '' {s : ℝ | ∃ ψ : Fock (Site d L × Fin 2),
          ψ ∈ fixedSiteSector d L Finset.univ ∧ ‖ψ‖ = 1 ∧ s = (⟪ψ, (-exchangeOp d L) ψ⟫_ℂ).re} := by
      ext r
      constructor
      · rintro ⟨ψ, hψ, hψn, rfl⟩
        exact ⟨(⟪ψ, (-exchangeOp d L) ψ⟫_ℂ).re, ⟨ψ, hψ, hψn, rfl⟩, (hval ψ hψ).symm⟩
      · rintro ⟨s, ⟨ψ, hψ, hψn, rfl⟩, rfl⟩
        exact ⟨ψ, hψ, hψn, (hval ψ hψ).symm⟩
    unfold groundEnergy
    rw [hset]
    have hmul : sInf ((fun s => J * s) '' {s : ℝ | ∃ ψ : Fock (Site d L × Fin 2),
        ψ ∈ fixedSiteSector d L Finset.univ ∧ ‖ψ‖ = 1 ∧ s = (⟪ψ, (-exchangeOp d L) ψ⟫_ℂ).re}) =
        J * sInf {s : ℝ | ∃ ψ : Fock (Site d L × Fin 2),
          ψ ∈ fixedSiteSector d L Finset.univ ∧ ‖ψ‖ = 1 ∧ s = (⟪ψ, (-exchangeOp d L) ψ⟫_ℂ).re} := by
      obtain ⟨ψ₀, h1, h2, h3⟩ := groundEnergy_attained (-exchangeOp d L)
        (fixedSiteSector d L Finset.univ) (fixedSiteSector_exists_unit d L Finset.univ)
      apply IsLeast.csInf_eq
      refine ⟨⟨_, ⟨ψ₀, h1, h2, rfl⟩, ?_⟩, ?_⟩
      · unfold groundEnergy at h3
        rw [h3]
      · rintro _ ⟨s, ⟨ψ, hψ1, hψ2, rfl⟩, rfl⟩
        exact mul_le_mul_of_nonneg_left (groundEnergy_le_of_unit _ _ ψ hψ1 hψ2) hJ.le
    rw [hmul]
    ring
  rw [hE]
  unfold aL
  field_simp [hJ.ne', hNpos.ne']

lemma swapSpin_invol {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) :
    swapSpin x y (swapSpin x y σ) = σ := by
  ext z
  unfold swapSpin
  by_cases hzy : z = y
  · subst hzy
    by_cases hxy : x = z
    · subst hxy; simp
    · rw [Function.update_self, Function.update_of_ne hxy, Function.update_self]
  · by_cases hzx : z = x
    · subst hzx; rw [Function.update_of_ne hzy, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hzy, Function.update_of_ne hzx,
        Function.update_of_ne hzy, Function.update_of_ne hzx]

/-- Hopping has zero expectation in any fixed-site sector `ℋ_S`. -/
lemma fixedSiteSector_hopping_zero (S : Finset (Site d L)) {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ fixedSiteSector d L S) :
    ⟪ψ, (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
      projectionOp (Site d L)) ψ⟫_ℂ = 0 := by
  have hproj : projectionOp (Site d L) ψ = ψ := by
    ext C
    dsimp only [projectionOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with h
    · rfl
    · exact (hψ C (fun hc => h hc.1)).symm
  rw [Module.End.mul_apply, Module.End.mul_apply, hproj]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_eq_zero fun C _ => ?_
  by_cases hC : NoDouble C ∧ occSites C = S
  · have hzero : (projectionOp (Site d L) (hoppingOp (torusGraph d L) ψ)) C = 0 := by
      dsimp only [projectionOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      rw [if_pos hC.1]
      unfold hoppingOp
      rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hadj
      · rw [LinearMap.coe_sum, Finset.sum_apply, piLp_sum_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        change (create (x, σ) (annihilate (y, σ) ψ)) C = 0
        dsimp only [create, annihilate, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
        split_ifs with h1 h2
        · simp
        · have hnot : ¬(NoDouble (insert (y, σ) (C.erase (x, σ))) ∧
              occSites (insert (y, σ) (C.erase (x, σ))) = S) := by
            intro ⟨hnd', hocc'⟩
            have hnotx : x ∉ occSites (insert (y, σ) (C.erase (x, σ))) := by
              intro hxmem
              obtain ⟨⟨z, τ⟩, hzt, hzx⟩ := Finset.mem_image.mp hxmem
              dsimp only at hzx; subst hzx
              simp only [Finset.mem_insert, Finset.mem_erase] at hzt
              rcases hzt with hEq | ⟨hne, hCmem⟩
              · exact hadj.ne (congrArg Prod.fst hEq)
              · exact noDouble_other_spin_not_mem hC.1 h1 (fun h => hne (by subst h; rfl)) hCmem
            have hxS : x ∈ S := hC.2 ▸ Finset.mem_image.mpr ⟨(x, σ), h1, rfl⟩
            exact hnotx (hocc'.symm ▸ hxS)
          rw [hψ _ hnot, mul_zero, mul_zero]
        · rfl
      · rfl
    rw [hzero, zero_mul]
  · rw [hψ C hC, map_zero, mul_zero]

/-- Trivial upper bound `aL d L ≤ d` (since there are at most `d * L^d` bonds and each `P_{xy} ≤ 1`). -/
theorem aL_le_d (_hd : 1 ≤ d) (_hL : 4 ∣ L) : aL d L ≤ (d : ℝ) := by
  have hNpos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne L))
  unfold aL
  rw [div_le_iff₀ hNpos, exchangeMax_eq_spinExchangeMax]
  unfold spinExchangeMax
  let U : Finset (Site d L) := Finset.univ
  apply csSup_le
  · let φ0 : SpinVec U := WithLp.toLp 2 (Pi.single (fun _ => (0 : Fin 2)) (1 : ℂ))
    have hnorm : ‖φ0‖ = 1 := by
      have hsq : ‖φ0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have ht : ∀ σ : U → Fin 2, ‖φ0 σ‖ ^ 2 = if σ = (fun _ => (0 : Fin 2)) then (1 : ℝ) else 0 :=
          fun σ => by
            by_cases h : σ = fun _ => (0 : Fin 2)
            · subst h; simp [φ0]
            · simp [φ0, h]
        simp [ht]
      nlinarith [norm_nonneg φ0]
    exact ⟨_, φ0, hnorm, rfl⟩
  · rintro r ⟨φ, hφn, rfl⟩
    unfold spinExchangeOp
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, inner_smul_right,
      inner_sum]
    have hre : ((1 / 2 : ℂ) * ∑ x : U, ∑ y : U,
        ⟪φ, (if (torusGraph d L).Adj x.1 y.1 then spinSinglet x y else 0) φ⟫_ℂ).re =
        (1 / 2 : ℝ) * ∑ x : U, ∑ y : U,
          if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [hre]
    have hsing : ∀ x y : U, (⟪φ, spinSinglet x y φ⟫_ℂ).re ≤ 1 := by
      intro x y
      have hle : (⟪φ, spinSinglet x y φ⟫_ℂ).re ≤ ‖φ‖ ^ 2 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum, EuclideanSpace.norm_sq_eq]
        have hswap_sum : (∑ σ : U → Fin 2, ‖φ (swapSpin x y σ)‖ ^ 2) = ∑ σ : U → Fin 2, ‖φ σ‖ ^ 2 := by
          refine Finset.sum_bij (fun σ _ => swapSpin x y σ) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro σ₁ _ σ₂ _ hEq
            rw [← swapSpin_invol x y σ₁, ← swapSpin_invol x y σ₂, hEq]
          · intro τ _
            exact ⟨swapSpin x y τ, Finset.mem_univ _, swapSpin_invol x y τ⟩
        have hpt : ∀ σ : U → Fin 2,
            ((spinSinglet x y φ) σ * (starRingEnd ℂ) (φ σ)).re ≤
              (3 / 4 : ℝ) * ‖φ σ‖ ^ 2 + (1 / 4 : ℝ) * ‖φ (swapSpin x y σ)‖ ^ 2 := by
          intro σ
          change ((if σ x = σ y then (0 : ℂ) else
              (1 / 2 : ℂ) * (φ σ - φ (swapSpin x y σ))) * (starRingEnd ℂ) (φ σ)).re ≤ _
          split_ifs
          · simp; positivity
          · have hre1 : ((1 / 2 : ℂ) * (φ σ - φ (swapSpin x y σ)) * (starRingEnd ℂ) (φ σ)).re =
                (1 / 2 : ℝ) * ‖φ σ‖ ^ 2 - (1 / 2 : ℝ) * (φ (swapSpin x y σ) * (starRingEnd ℂ) (φ σ)).re := by
              have h1 : (1 / 2 : ℂ) * (φ σ - φ (swapSpin x y σ)) * (starRingEnd ℂ) (φ σ) =
                  ((1 / 2 : ℝ) : ℂ) * (φ σ * (starRingEnd ℂ) (φ σ) -
                    φ (swapSpin x y σ) * (starRingEnd ℂ) (φ σ)) := by
                push_cast; ring
              rw [h1, Complex.re_ofReal_mul, Complex.sub_re, Complex.mul_conj',
                ← Complex.ofReal_pow, Complex.ofReal_re]
              ring
            rw [hre1]
            have hcs : |(φ (swapSpin x y σ) * (starRingEnd ℂ) (φ σ)).re| ≤
                ‖φ (swapSpin x y σ)‖ * ‖φ σ‖ := by
              calc |(φ (swapSpin x y σ) * (starRingEnd ℂ) (φ σ)).re|
                  ≤ ‖φ (swapSpin x y σ) * (starRingEnd ℂ) (φ σ)‖ := Complex.abs_re_le_norm _
                _ = ‖φ (swapSpin x y σ)‖ * ‖φ σ‖ := by rw [norm_mul, RCLike.norm_conj]
            have hneg := neg_abs_le (φ (swapSpin x y σ) * (starRingEnd ℂ) (φ σ)).re
            nlinarith [sq_nonneg (‖φ (swapSpin x y σ)‖ - ‖φ σ‖)]
        calc ∑ σ : U → Fin 2, ((spinSinglet x y φ) σ * (starRingEnd ℂ) (φ σ)).re
            ≤ ∑ σ : U → Fin 2, ((3 / 4 : ℝ) * ‖φ σ‖ ^ 2 + (1 / 4 : ℝ) * ‖φ (swapSpin x y σ)‖ ^ 2) :=
              Finset.sum_le_sum fun σ _ => hpt σ
          _ = (3 / 4 : ℝ) * (∑ σ : U → Fin 2, ‖φ σ‖ ^ 2) +
                (1 / 4 : ℝ) * (∑ σ : U → Fin 2, ‖φ (swapSpin x y σ)‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = ∑ σ : U → Fin 2, ‖φ σ‖ ^ 2 := by rw [hswap_sum]; ring
      rw [hφn, one_pow] at hle
      exact hle
    have hdeg : ∀ x : Site d L, (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y).card ≤ 2 * d := by
      intro x
      have hsub : (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y) ⊆
          (Finset.univ.image fun j : Fin d => x + Pi.single j 1) ∪
          (Finset.univ.image fun j : Fin d => x - Pi.single j 1) := by
        intro y hy
        have hadj : (torusGraph d L).Adj x y := (Finset.mem_filter.mp hy).2
        obtain ⟨_, j, rfl | hx⟩ := hadj
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩)
          rw [hx, add_sub_cancel_right]
      calc (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y).card
          ≤ ((Finset.univ.image fun j : Fin d => x + Pi.single j 1) ∪
              (Finset.univ.image fun j : Fin d => x - Pi.single j 1)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.image fun j : Fin d => x + Pi.single j 1).card +
              (Finset.univ.image fun j : Fin d => x - Pi.single j 1).card := Finset.card_union_le _ _
        _ ≤ d + d := add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
        _ = 2 * d := by ring
    calc (1 / 2 : ℝ) * ∑ x : U, ∑ y : U,
            (if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0)
        ≤ (1 / 2 : ℝ) * ∑ x : U, ∑ y : U,
            (if (torusGraph d L).Adj x.1 y.1 then (1 : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (by norm_num)
          split_ifs
          · exact hsing x y
          · exact le_refl 0
      _ ≤ (1 / 2 : ℝ) * ∑ _x : U, (2 * (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
          have h1 : (∑ y : U, (if (torusGraph d L).Adj x.1 y.1 then (1 : ℝ) else 0)) =
              ((Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x.1 y).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort U]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp
          rw [h1]
          exact_mod_cast hdeg x.1
      _ = (d : ℝ) * ((L ^ d : ℕ) : ℝ) := by
          simp [U, Site, ZMod.card]
          ring

end SectorDecompAndHopping

end StrongExchangeTJ

end
