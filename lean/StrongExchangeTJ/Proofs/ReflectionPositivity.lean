-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All
public import StrongExchangeTJ.Proofs.AndersonAndDimer
public import StrongExchangeTJ.Proofs.SpinDefs
public import StrongExchangeTJ.Proofs.Schmidt

/-! # Lemma 2.1: Reflection Positivity with Holes on Pure Spin Space -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

/-! ### Sesquilinear forms of monomial operators -/

private def mf {α : Type*} [Fintype α] (u : α → ℂ) (c : α → ℝ) (f : α → α) (v : α → ℂ) : ℂ :=
  ∑ a, (starRingEnd ℂ) (u a) * (c a : ℂ) * v (f a)

private def gf {α β : Type*} [Fintype α] [Fintype β] (ψ : α → β → ℂ)
    (c : α → ℝ) (f : α → α) (d : β → ℝ) (g : β → β) : ℂ :=
  ∑ a, ∑ b, (starRingEnd ℂ) (ψ a b) * ((c a : ℂ) * (d b : ℂ)) * ψ (f a) (g b)

private def one1 {α : Type*} : α → ℝ := fun _ => 1

private lemma sum4 {α β ι κ : Type*} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    (F : α → β → ι → κ → ℂ) :
    ∑ a, ∑ b, ∑ i, ∑ l, F a b i l = ∑ i, ∑ l, ∑ a, ∑ b, F a b i l :=
  calc ∑ a, ∑ b, ∑ i, ∑ l, F a b i l
      = ∑ a, ∑ i, ∑ b, ∑ l, F a b i l :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ l, F a b i l := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ l, ∑ b, F a b i l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ a, ∑ b, F a b i l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

private lemma mf_conj {α : Type*} [Fintype α] (u : α → ℂ) (c : α → ℝ) (f : α → α) (v : α → ℂ) :
    mf (fun a => (starRingEnd ℂ) (u a)) c f (fun a => (starRingEnd ℂ) (v a)) =
      (starRingEnd ℂ) (mf u c f v) := by
  unfold mf
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, Complex.conj_ofReal]

private lemma gf_schmidt {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (s : ι → ℝ) (u : ι → α → ℂ) (w : ι → β → ℂ) (ψ : α → β → ℂ)
    (h : ∀ a b, ψ a b = ∑ i, (s i : ℂ) * u i a * w i b)
    (c : α → ℝ) (f : α → α) (d : β → ℝ) (g : β → β) :
    gf ψ c f d g =
      ∑ i, ∑ l, ((s i : ℂ) * (s l : ℂ)) * (mf (u i) c f (u l) * mf (w i) d g (w l)) := by
  have h1 : gf ψ c f d g = ∑ a, ∑ b, ∑ i, ∑ l, ((s i : ℂ) * (s l : ℂ)) *
      (((starRingEnd ℂ) (u i a) * (c a : ℂ) * u l (f a)) *
        ((starRingEnd ℂ) (w i b) * (d b : ℂ) * w l (g b))) := by
    unfold gf
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h a b, h (f a) (g b), map_sum, Finset.sum_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal]
    ring
  rw [h1, sum4]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  unfold mf
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma gf_left {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (u : ι → α → ℂ) (w : ι → β → ℂ) (ψ : α → β → ℂ)
    (h : ∀ a b, ψ a b = ∑ i, (s i : ℂ) * u i a * w i b)
    (hw : ∀ i l, mf (w i) one1 id (w l) = if i = l then 1 else 0)
    (c : α → ℝ) (f : α → α) :
    gf ψ c f one1 id = ∑ i, ((s i : ℂ) * (s i : ℂ)) * mf (u i) c f (u i) := by
  rw [gf_schmidt s u w ψ h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [hw, ite_eq_left rfl, mul_one]
  · intro l _ hl
    rw [hw, ite_eq_right (Ne.symm hl), mul_zero, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma gf_right {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (u : ι → α → ℂ) (w : ι → β → ℂ) (ψ : α → β → ℂ)
    (h : ∀ a b, ψ a b = ∑ i, (s i : ℂ) * u i a * w i b)
    (hu : ∀ i l, mf (u i) one1 id (u l) = if i = l then 1 else 0)
    (d : β → ℝ) (g : β → β) :
    gf ψ one1 id d g = ∑ i, ((s i : ℂ) * (s i : ℂ)) * mf (w i) d g (w i) := by
  rw [gf_schmidt s u w ψ h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [hu, ite_eq_left rfl, one_mul]
  · intro l _ hl
    rw [hu, ite_eq_right (Ne.symm hl), zero_mul, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma re_diag (s t : ℝ) (z : ℂ) :
    (((s : ℂ) * (t : ℂ)) * (z * (starRingEnd ℂ) z)).re = s * t * Complex.normSq z := by
  rw [Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma re_cross (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (z w : ℂ) :
    (((s : ℂ) * (t : ℂ)) * (z * w)).re ≤
      (1 / 2 : ℝ) * (s * t * Complex.normSq z) + (1 / 2 : ℝ) * (s * t * Complex.normSq w) := by
  have h1 : (((s : ℂ) * (t : ℂ)) * (z * w)).re = s * t * (z.re * w.re - z.im * w.im) := by
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.mul_re]
  have h2 : z.re * w.re - z.im * w.im ≤
      (1 / 2 : ℝ) * Complex.normSq z + (1 / 2 : ℝ) * Complex.normSq w := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (z.re - w.re), mul_self_nonneg (z.im + w.im)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hs ht).le
  rw [h1]
  linarith

private lemma mirror_re {α ι : Type*} [Fintype α] [Fintype ι]
    (s : ι → ℝ) (u : ι → α → ℂ) (c : α → ℝ) (f : α → α) :
    (gf (fun a a' => ∑ i, (s i : ℂ) * u i a * (starRingEnd ℂ) (u i a')) c f c f).re =
      ∑ i, ∑ l, s i * s l * Complex.normSq (mf (u i) c f (u l)) := by
  rw [gf_schmidt s u (fun i a => (starRingEnd ℂ) (u i a)) _ (fun _ _ => rfl), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mf_conj, re_diag]

private lemma orth_conj {α ι : Type*} [Fintype α] [DecidableEq ι] (u : ι → α → ℂ)
    (hu : ∀ i l, mf (u i) one1 id (u l) = if i = l then 1 else 0) (i l : ι) :
    mf (fun a => (starRingEnd ℂ) (u i a)) one1 id (fun a => (starRingEnd ℂ) (u l a)) =
      if i = l then 1 else 0 := by
  rw [mf_conj, hu]
  split_ifs
  · exact map_one _
  · exact map_zero _

private lemma mirror_left {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (u : ι → α → ℂ)
    (hu : ∀ i l, mf (u i) one1 id (u l) = if i = l then 1 else 0)
    (c : α → ℝ) (f : α → α) :
    gf (fun a a' => ∑ i, (s i : ℂ) * u i a * (starRingEnd ℂ) (u i a')) c f one1 id =
      ∑ i, ((s i : ℂ) * (s i : ℂ)) * mf (u i) c f (u i) :=
  gf_left s u (fun i a => (starRingEnd ℂ) (u i a)) _ (fun _ _ => rfl) (orth_conj u hu) c f

private lemma mirror_right {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (u : ι → α → ℂ)
    (hu : ∀ i l, mf (u i) one1 id (u l) = if i = l then 1 else 0)
    (c : α → ℝ) (f : α → α) :
    (gf (fun a a' => ∑ i, (s i : ℂ) * u i a * (starRingEnd ℂ) (u i a')) one1 id c f).re =
      (∑ i, ((s i : ℂ) * (s i : ℂ)) * mf (u i) c f (u i)).re := by
  rw [gf_right s u (fun i a => (starRingEnd ℂ) (u i a)) _ (fun _ _ => rfl) hu c f,
    Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mf_conj, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.conj_re]

/-- The two mirrored states of a bipartite state. -/
private lemma mirror {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (u : ι → α → ℂ) (w : ι → β → ℂ) (ψ : α → β → ℂ)
    (h : ∀ a b, ψ a b = ∑ i, (s i : ℂ) * u i a * w i b)
    (hs : ∀ i, 0 < s i) (hsum : ∑ i, s i ^ 2 = 1)
    (hu : ∀ i l, mf (u i) one1 id (u l) = if i = l then 1 else 0)
    (hw : ∀ i l, mf (w i) one1 id (w l) = if i = l then 1 else 0) :
    ∃ (ψm : α → α → ℂ) (ψp : β → β → ℂ),
      gf ψm one1 id one1 id = 1 ∧ gf ψp one1 id one1 id = 1 ∧
      (∀ c f, (gf ψm c f one1 id).re = (gf ψ c f one1 id).re) ∧
      (∀ c f, (gf ψm one1 id c f).re = (gf ψ c f one1 id).re) ∧
      (∀ d g, (gf ψp d g one1 id).re = (gf ψ one1 id d g).re) ∧
      (∀ d g, (gf ψp one1 id d g).re = (gf ψ one1 id d g).re) ∧
      (∀ c f d g, (gf ψ c f d g).re ≤
        (1 / 2 : ℝ) * (gf ψm c f c f).re + (1 / 2 : ℝ) * (gf ψp d g d g).re) ∧
      (∀ c f, 0 ≤ (gf ψm c f c f).re) ∧ (∀ d g, 0 ≤ (gf ψp d g d g).re) := by
  have hsumC : ∑ i, ((s i : ℂ) * (s i : ℂ)) = 1 := by
    rw [← Complex.ofReal_one, ← hsum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, pow_two]
  refine ⟨fun a a' => ∑ i, (s i : ℂ) * u i a * (starRingEnd ℂ) (u i a'),
    fun a a' => ∑ i, (s i : ℂ) * w i a * (starRingEnd ℂ) (w i a'), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [mirror_left s u hu, ← hsumC]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu, ite_eq_left rfl, mul_one]
  · rw [mirror_left s w hw, ← hsumC]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, ite_eq_left rfl, mul_one]
  · intro c f
    rw [mirror_left s u hu, gf_left s u w ψ h hw]
  · intro c f
    rw [mirror_right s u hu, gf_left s u w ψ h hw]
  · intro d g
    rw [mirror_left s w hw, gf_right s u w ψ h hu]
  · intro d g
    rw [mirror_right s w hw, gf_right s u w ψ h hu]
  · intro c f d g
    rw [mirror_re, mirror_re, gf_schmidt s u w ψ h, Complex.re_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => re_cross _ _ (hs i) (hs l) _ _
  · intro c f
    rw [mirror_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_pos (hs i) (hs l)).le (Complex.normSq_nonneg _)
  · intro c f
    rw [mirror_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_pos (hs i) (hs l)).le (Complex.normSq_nonneg _)

/-! ### Bond forms -/

private def neq {A : Type*} (a a' : A) : (A → Fin 2) → ℝ :=
  fun σ => if σ a = σ a' then 0 else 1

private def isv {A : Type*} (a : A) (s : Fin 2) : (A → Fin 2) → ℝ :=
  fun σ => if σ a = s then 1 else 0

private def upv {A : Type*} [DecidableEq A] (a : A) (t : Fin 2) : (A → Fin 2) → (A → Fin 2) :=
  fun σ => Function.update σ a t

private def lb {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ψ : (A → Fin 2) → (B → Fin 2) → ℂ) (a a' : A) : ℂ :=
  (1 / 2 : ℂ) * (gf ψ (neq a a') id one1 id - gf ψ (neq a a') (swapSpin a a') one1 id)

private def rb {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ψ : (A → Fin 2) → (B → Fin 2) → ℂ) (b b' : B) : ℂ :=
  (1 / 2 : ℂ) * (gf ψ one1 id (neq b b') id - gf ψ one1 id (neq b b') (swapSpin b b'))

private def cr {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ψ : (A → Fin 2) → (B → Fin 2) → ℂ) (a : A) (b : B) : ℂ :=
  (1 / 2 : ℂ) * ∑ s : Fin 2, ∑ t : Fin 2, gf ψ (isv a s) (upv a t) (isv b s) (upv b t)

private def pf {V : Type*} [Fintype V] [DecidableEq V] (φ : (V → Fin 2) → ℂ) (x y : V) : ℂ :=
  ∑ ω, (starRingEnd ℂ) (φ ω) *
    (if ω x = ω y then 0 else (1 / 2 : ℂ) * (φ ω - φ (swapSpin x y ω)))

private lemma half_re (z : ℂ) : ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := by
  have h : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [h, Complex.re_ofReal_mul]

/-- Real energy of a bipartite state, bond by bond. -/
private def hh {X : Type*} [DecidableEq X] (R : X → X → Prop) [DecidableRel R]
    (D : X → Prop) [DecidablePred D] (A B : Finset X)
    (ψ : (A → Fin 2) → (B → Fin 2) → ℂ) : ℝ :=
  (∑ a : A, ∑ a' : A, if R a.1 a'.1 then (lb ψ a a').re else 0) +
    (∑ b : B, ∑ b' : B, if R b.1 b'.1 then (rb ψ b b').re else 0) +
    2 * ∑ a : A, ∑ b : B, if a.1 = b.1 ∧ D a.1 then (cr ψ a b).re else 0

private lemma sum_le_one_right {X : Type*} [DecidableEq X] (D : X → Prop) [DecidablePred D]
    (B : Finset X) (x : X) (c : ℝ) (hc : 0 ≤ c) :
    ∑ b : B, (if x = b.1 ∧ D x then c else 0) ≤ if D x then c else 0 := by
  by_cases h : x ∈ B
  · rw [Finset.sum_eq_single (⟨x, h⟩ : B)]
    · by_cases hD : D x
      · rw [ite_eq_left ⟨rfl, hD⟩, ite_eq_left hD]
      · rw [ite_eq_right (fun h' => hD h'.2), ite_eq_right hD]
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Subtype.ext h'.1.symm)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_zero]
    · split_ifs
      · exact hc
      · exact le_refl _
    · intro b _
      refine ite_eq_right fun h' => h ?_
      rw [h'.1]
      exact b.2

private lemma sum_diag {X : Type*} [DecidableEq X] (D : X → Prop) [DecidablePred D]
    (A : Finset X) (F : A → A → ℝ) :
    ∑ a : A, ∑ a' : A, (if a.1 = a'.1 ∧ D a.1 then F a a' else 0) =
      ∑ a : A, if D a.1 then F a a else 0 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · by_cases hD : D a.1
    · rw [ite_eq_left ⟨rfl, hD⟩, ite_eq_left hD]
    · rw [ite_eq_right (fun h' => hD h'.2), ite_eq_right hD]
  · intro b _ hb
    exact ite_eq_right fun h' => hb (Subtype.ext h'.1.symm)
  · intro h'
    exact absurd (Finset.mem_univ _) h'

private lemma cross_sum_le {X : Type*} [DecidableEq X] (D : X → Prop) [DecidablePred D]
    (A B : Finset X) (F : A → B → ℝ) (P : A → ℝ) (Q : B → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hQ : ∀ b, 0 ≤ Q b)
    (hF : ∀ a b, F a b ≤ (1 / 2 : ℝ) * P a + (1 / 2 : ℝ) * Q b) :
    ∑ a : A, ∑ b : B, (if a.1 = b.1 ∧ D a.1 then F a b else 0) ≤
      (1 / 2 : ℝ) * (∑ a : A, if D a.1 then P a else 0) +
        (1 / 2 : ℝ) * (∑ b : B, if D b.1 then Q b else 0) := by
  have h1 : ∑ a : A, ∑ b : B, (if a.1 = b.1 ∧ D a.1 then F a b else 0) ≤
      ∑ a : A, ∑ b : B, ((1 / 2 : ℝ) * (if a.1 = b.1 ∧ D a.1 then P a else 0) +
        (1 / 2 : ℝ) * (if b.1 = a.1 ∧ D b.1 then Q b else 0)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases h : a.1 = b.1 ∧ D a.1
    · have h' : b.1 = a.1 ∧ D b.1 := ⟨h.1.symm, h.1 ▸ h.2⟩
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h']
      exact hF a b
    · have h' : ¬ (b.1 = a.1 ∧ D b.1) := fun h' => h ⟨h'.1.symm, h'.1 ▸ h'.2⟩
      rw [ite_eq_right h, ite_eq_right h, ite_eq_right h', mul_zero, add_zero]
  have h2 : ∑ a : A, ∑ b : B, (if a.1 = b.1 ∧ D a.1 then P a else 0) ≤
      ∑ a : A, if D a.1 then P a else 0 :=
    Finset.sum_le_sum fun a _ => sum_le_one_right D B a.1 (P a) (hP a)
  have h3 : ∑ a : A, ∑ b : B, (if b.1 = a.1 ∧ D b.1 then Q b else 0) ≤
      ∑ b : B, if D b.1 then Q b else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun b _ => sum_le_one_right D A b.1 (Q b) (hQ b)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

private lemma cr_re {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ψ : (A → Fin 2) → (B → Fin 2) → ℂ) (a : A) (b : B) :
    (cr ψ a b).re = (1 / 2 : ℝ) * ∑ s : Fin 2, ∑ t : Fin 2,
      (gf ψ (isv a s) (upv a t) (isv b s) (upv b t)).re := by
  unfold cr
  rw [half_re, Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Complex.re_sum]

/-- The reflection inequality for the bond energies. -/
private lemma main_ineq {X : Type*} [DecidableEq X] (R : X → X → Prop) [DecidableRel R]
    (D : X → Prop) [DecidablePred D] (A B : Finset X)
    (ψ : (A → Fin 2) → (B → Fin 2) → ℂ)
    (ψm : (A → Fin 2) → (A → Fin 2) → ℂ) (ψp : (B → Fin 2) → (B → Fin 2) → ℂ)
    (h1 : ∀ c f, (gf ψm c f one1 id).re = (gf ψ c f one1 id).re)
    (h2 : ∀ c f, (gf ψm one1 id c f).re = (gf ψ c f one1 id).re)
    (h3 : ∀ d g, (gf ψp d g one1 id).re = (gf ψ one1 id d g).re)
    (h4 : ∀ d g, (gf ψp one1 id d g).re = (gf ψ one1 id d g).re)
    (h5 : ∀ c f d g, (gf ψ c f d g).re ≤
        (1 / 2 : ℝ) * (gf ψm c f c f).re + (1 / 2 : ℝ) * (gf ψp d g d g).re)
    (h6 : ∀ c f, 0 ≤ (gf ψm c f c f).re) (h7 : ∀ d g, 0 ≤ (gf ψp d g d g).re) :
    hh R D A B ψ ≤ (1 / 2 : ℝ) * hh R D A A ψm + (1 / 2 : ℝ) * hh R D B B ψp := by
  have e1 : ∀ a a' : A, (lb ψm a a').re = (lb ψ a a').re := fun a a' => by
    unfold lb
    rw [half_re, half_re, Complex.sub_re, Complex.sub_re, h1, h1]
  have e2 : ∀ a a' : A, (rb ψm a a').re = (lb ψ a a').re := fun a a' => by
    unfold lb rb
    rw [half_re, half_re, Complex.sub_re, Complex.sub_re, h2, h2]
  have e3 : ∀ a a' : B, (lb ψp a a').re = (rb ψ a a').re := fun a a' => by
    unfold lb rb
    rw [half_re, half_re, Complex.sub_re, Complex.sub_re, h3, h3]
  have e4 : ∀ a a' : B, (rb ψp a a').re = (rb ψ a a').re := fun a a' => by
    unfold rb
    rw [half_re, half_re, Complex.sub_re, Complex.sub_re, h4, h4]
  have hP : ∀ a : A, 0 ≤ (cr ψm a a).re := fun a => by
    rw [cr_re]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => h6 _ _)
  have hQ : ∀ b : B, 0 ≤ (cr ψp b b).re := fun b => by
    rw [cr_re]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => h7 _ _)
  have hF : ∀ (a : A) (b : B), (cr ψ a b).re ≤
      (1 / 2 : ℝ) * (cr ψm a a).re + (1 / 2 : ℝ) * (cr ψp b b).re := fun a b => by
    rw [cr_re, cr_re, cr_re]
    simp only [Fin.sum_univ_two]
    have q00 := h5 (isv a 0) (upv a 0) (isv b 0) (upv b 0)
    have q01 := h5 (isv a 0) (upv a 1) (isv b 0) (upv b 1)
    have q10 := h5 (isv a 1) (upv a 0) (isv b 1) (upv b 0)
    have q11 := h5 (isv a 1) (upv a 1) (isv b 1) (upv b 1)
    linarith
  have hc := cross_sum_le D A B (fun a b => (cr ψ a b).re) (fun a => (cr ψm a a).re)
    (fun b => (cr ψp b b).re) hP hQ hF
  unfold hh
  rw [sum_diag D A (fun a a' => (cr ψm a a').re), sum_diag D B (fun a a' => (cr ψp a a').re)]
  simp only [e1, e2, e3, e4]
  linarith

/-! ### Transport from one spin system to two halves -/

private lemma fl_fl (t : Fin 2) : 1 - (1 - t) = t := by
  revert t; decide

private def cfg {A B V : Type*} (e : A ⊕ B ≃ V) (σ : A → Fin 2) (τ : B → Fin 2) : V → Fin 2 :=
  fun v => Sum.elim σ (fun b => 1 - τ b) (e.symm v)

private lemma cfg_inl {A B V : Type*} (e : A ⊕ B ≃ V) (σ : A → Fin 2) (τ : B → Fin 2) (a : A) :
    cfg e σ τ (e (Sum.inl a)) = σ a := by
  unfold cfg
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

private lemma cfg_inr {A B V : Type*} (e : A ⊕ B ≃ V) (σ : A → Fin 2) (τ : B → Fin 2) (b : B) :
    cfg e σ τ (e (Sum.inr b)) = 1 - τ b := by
  unfold cfg
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

private lemma ext_halves {A B V : Type*} (e : A ⊕ B ≃ V) (ω ω' : V → Fin 2)
    (h1 : ∀ a, ω (e (Sum.inl a)) = ω' (e (Sum.inl a)))
    (h2 : ∀ b, ω (e (Sum.inr b)) = ω' (e (Sum.inr b))) : ω = ω' := by
  funext v
  obtain ⟨z, rfl⟩ := e.surjective v
  rcases z with a | b
  · exact h1 a
  · exact h2 b

private def cfgEquiv {A B V : Type*} (e : A ⊕ B ≃ V) :
    (A → Fin 2) × (B → Fin 2) ≃ (V → Fin 2) where
  toFun p := cfg e p.1 p.2
  invFun ω := (fun a => ω (e (Sum.inl a)), fun b => 1 - ω (e (Sum.inr b)))
  left_inv p := by
    refine Prod.ext (funext fun a => cfg_inl e p.1 p.2 a) (funext fun b => ?_)
    show 1 - cfg e p.1 p.2 (e (Sum.inr b)) = p.2 b
    rw [cfg_inr, fl_fl]
  right_inv ω := by
    refine ext_halves e _ _ (fun a => ?_) (fun b => ?_)
    · exact cfg_inl e _ _ a
    · exact (cfg_inr e _ _ b).trans (fl_fl _)

private lemma sum_cfg {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] [DecidableEq A]
    [DecidableEq B] [DecidableEq V] (e : A ⊕ B ≃ V) (F : (V → Fin 2) → ℂ) :
    ∑ ω, F ω = ∑ σ, ∑ τ, F (cfg e σ τ) := by
  rw [← Equiv.sum_comp (cfgEquiv e) F, Fintype.sum_prod_type]
  rfl

private def sg {B : Type*} [Fintype B] (τ : B → Fin 2) : ℝ := ∏ b, if τ b = 0 then 1 else -1

private lemma sg_sq {B : Type*} [Fintype B] (τ : B → Fin 2) : sg τ * sg τ = 1 := by
  unfold sg
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun b _ => ?_
  split_ifs <;> norm_num

private lemma sg_sqC {B : Type*} [Fintype B] (τ : B → Fin 2) : (sg τ : ℂ) * (sg τ : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, sg_sq, Complex.ofReal_one]

private lemma swapSpin_eq {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) (z : V) :
    swapSpin x y σ z = if z = y then σ x else if z = x then σ y else σ z := by
  unfold swapSpin
  rw [Function.update_apply, Function.update_apply]

private lemma swapSpin_perm {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) (z : V) :
    swapSpin x y σ z = σ (Equiv.swap x y z) := by
  rw [swapSpin_eq, Equiv.swap_apply_def]
  by_cases h1 : z = x
  · by_cases h2 : z = y
    · rw [ite_eq_left h2, ite_eq_left h1, ← h2, h1]
    · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : z = y
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

private lemma swapSpin_symm {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) :
    swapSpin x y σ = swapSpin y x σ := by
  funext z
  rw [swapSpin_perm, swapSpin_perm, Equiv.swap_comm]

private lemma sg_swap {B : Type*} [Fintype B] [DecidableEq B] (b b' : B) (τ : B → Fin 2) :
    sg (swapSpin b b' τ) = sg τ := by
  unfold sg
  simp only [swapSpin_perm]
  exact Equiv.prod_comp (Equiv.swap b b') (fun z => if τ z = 0 then (1 : ℝ) else -1)

private lemma sg_flip {B : Type*} [Fintype B] [DecidableEq B] (b : B) (τ : B → Fin 2) :
    sg (Function.update τ b (1 - τ b)) = - sg τ := by
  unfold sg
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase Finset.univ (fun z => if τ z = 0 then (1 : ℝ) else -1)
      (Finset.mem_univ b)]
  have h1 : ∏ z ∈ Finset.univ.erase b,
      (if Function.update τ b (1 - τ b) z = 0 then (1 : ℝ) else -1) =
      ∏ z ∈ Finset.univ.erase b, (if τ z = 0 then (1 : ℝ) else -1) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  have h2 : ∀ t : Fin 2, (if 1 - t = 0 then (1 : ℝ) else -1) = - (if t = 0 then (1 : ℝ) else -1) := by
    intro t
    fin_cases t <;> simp
  rw [h1, Function.update_self, h2, neg_mul]

private def pull {A B V : Type*} [Fintype B] (e : A ⊕ B ≃ V) (φ : (V → Fin 2) → ℂ) :
    (A → Fin 2) → (B → Fin 2) → ℂ :=
  fun σ τ => (sg τ : ℂ) * φ (cfg e σ τ)

private lemma pull_surj {A B V : Type*} [Fintype B] (e : A ⊕ B ≃ V)
    (ψ : (A → Fin 2) → (B → Fin 2) → ℂ) : ∃ φ : (V → Fin 2) → ℂ, pull e φ = ψ := by
  refine ⟨fun ω => (sg ((cfgEquiv e).symm ω).2 : ℂ) *
    ψ ((cfgEquiv e).symm ω).1 ((cfgEquiv e).symm ω).2, ?_⟩
  funext σ τ
  have h : (cfgEquiv e).symm (cfg e σ τ) = (σ, τ) := (cfgEquiv e).symm_apply_apply (σ, τ)
  show (sg τ : ℂ) * ((sg ((cfgEquiv e).symm (cfg e σ τ)).2 : ℂ) *
    ψ ((cfgEquiv e).symm (cfg e σ τ)).1 ((cfgEquiv e).symm (cfg e σ τ)).2) = ψ σ τ
  rw [h]
  show (sg τ : ℂ) * ((sg τ : ℂ) * ψ σ τ) = ψ σ τ
  rw [← mul_assoc, sg_sqC, one_mul]

private lemma pull_mul {A B V : Type*} [Fintype B] (e : A ⊕ B ≃ V) (φ : (V → Fin 2) → ℂ)
    (σ σ' : A → Fin 2) (τ τ' : B → Fin 2) (h : sg τ' = sg τ) :
    (starRingEnd ℂ) (pull e φ σ τ) * pull e φ σ' τ' =
      (starRingEnd ℂ) (φ (cfg e σ τ)) * φ (cfg e σ' τ') := by
  unfold pull
  rw [map_mul, Complex.conj_ofReal, h]
  linear_combination ((starRingEnd ℂ) (φ (cfg e σ τ)) * φ (cfg e σ' τ')) * sg_sqC τ

private lemma pull_mul_neg {A B V : Type*} [Fintype B] (e : A ⊕ B ≃ V) (φ : (V → Fin 2) → ℂ)
    (σ σ' : A → Fin 2) (τ τ' : B → Fin 2) (h : sg τ' = - sg τ) :
    (starRingEnd ℂ) (pull e φ σ τ) * pull e φ σ' τ' =
      - ((starRingEnd ℂ) (φ (cfg e σ τ)) * φ (cfg e σ' τ')) := by
  unfold pull
  rw [map_mul, Complex.conj_ofReal, h, Complex.ofReal_neg]
  linear_combination (-((starRingEnd ℂ) (φ (cfg e σ τ)) * φ (cfg e σ' τ'))) * sg_sqC τ

private lemma pull_norm {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] [DecidableEq A]
    [DecidableEq B] [DecidableEq V] (e : A ⊕ B ≃ V) (φ : (V → Fin 2) → ℂ) :
    gf (pull e φ) one1 id one1 id = ∑ ω, (starRingEnd ℂ) (φ ω) * φ ω := by
  rw [sum_cfg e]
  unfold gf
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [← pull_mul e φ σ σ τ τ rfl]
  simp only [one1, id, Complex.ofReal_one, mul_one]

section bonds

variable {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] [DecidableEq A]
  [DecidableEq B] [DecidableEq V] (e : A ⊕ B ≃ V) (φ : (V → Fin 2) → ℂ)

include e

private lemma swap_ll (a a' : A) (σ : A → Fin 2) (τ : B → Fin 2) :
    swapSpin (e (Sum.inl a)) (e (Sum.inl a')) (cfg e σ τ) = cfg e (swapSpin a a' σ) τ := by
  refine ext_halves e _ _ (fun z => ?_) (fun z => ?_)
  · rw [swapSpin_eq, cfg_inl, cfg_inl, cfg_inl, cfg_inl, swapSpin_eq]
    simp only [e.apply_eq_iff_eq, Sum.inl.injEq]
  · rw [swapSpin_eq, cfg_inr, cfg_inr]
    simp only [e.apply_eq_iff_eq, reduceCtorEq, ite_false]

private lemma swap_rr (b b' : B) (σ : A → Fin 2) (τ : B → Fin 2) :
    swapSpin (e (Sum.inr b)) (e (Sum.inr b')) (cfg e σ τ) = cfg e σ (swapSpin b b' τ) := by
  refine ext_halves e _ _ (fun z => ?_) (fun z => ?_)
  · rw [swapSpin_eq, cfg_inl, cfg_inl]
    simp only [e.apply_eq_iff_eq, reduceCtorEq, ite_false]
  · rw [swapSpin_eq, cfg_inr, cfg_inr, cfg_inr, cfg_inr, swapSpin_eq]
    simp only [e.apply_eq_iff_eq, Sum.inr.injEq]
    split_ifs <;> rfl

private lemma swap_lr (a : A) (b : B) (σ : A → Fin 2) (τ : B → Fin 2) (h : σ a = τ b) :
    swapSpin (e (Sum.inl a)) (e (Sum.inr b)) (cfg e σ τ) =
      cfg e (Function.update σ a (1 - σ a)) (Function.update τ b (1 - τ b)) := by
  refine ext_halves e _ _ (fun z => ?_) (fun z => ?_)
  · rw [swapSpin_eq, cfg_inl, cfg_inl, cfg_inr, cfg_inl, Function.update_apply, h]
    simp only [e.apply_eq_iff_eq, Sum.inl.injEq, reduceCtorEq, ite_false]
  · rw [swapSpin_eq, cfg_inl, cfg_inr, cfg_inr, cfg_inr, Function.update_apply, h]
    simp only [e.apply_eq_iff_eq, Sum.inr.injEq, reduceCtorEq, ite_false]
    split_ifs
    · exact (fl_fl _).symm
    · rfl

private lemma pf_ll (a a' : A) :
    pf φ (e (Sum.inl a)) (e (Sum.inl a')) = lb (pull e φ) a a' := by
  unfold pf lb gf
  rw [sum_cfg e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [swap_ll, cfg_inl, cfg_inl]
  have h1 := pull_mul e φ σ σ τ τ rfl
  have h2 := pull_mul e φ σ (swapSpin a a' σ) τ τ rfl
  simp only [neq, one1, id]
  split_ifs
  · simp only [Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
  · simp only [Complex.ofReal_one, mul_one]
    linear_combination (-(1 / 2 : ℂ)) * h1 + (1 / 2 : ℂ) * h2

private lemma pf_rr (b b' : B) :
    pf φ (e (Sum.inr b)) (e (Sum.inr b')) = rb (pull e φ) b b' := by
  unfold pf rb gf
  rw [sum_cfg e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [swap_rr, cfg_inr, cfg_inr]
  have h1 := pull_mul e φ σ σ τ τ rfl
  have h2 := pull_mul e φ σ σ τ (swapSpin b b' τ) (sg_swap b b' τ)
  have h3 : (1 - τ b = 1 - τ b') ↔ τ b = τ b' :=
    ⟨fun h => by rw [← fl_fl (τ b), h, fl_fl], fun h => by rw [h]⟩
  simp only [neq, one1, id, h3]
  split_ifs
  · simp only [Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
  · simp only [Complex.ofReal_one, mul_one]
    linear_combination (-(1 / 2 : ℂ)) * h1 + (1 / 2 : ℂ) * h2
private lemma pf_lr (a : A) (b : B) :
    pf φ (e (Sum.inl a)) (e (Sum.inr b)) = cr (pull e φ) a b := by
  unfold pf cr gf
  simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [sum_cfg e]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [cfg_inl, cfg_inr]
  have two : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  have f0 : (1 : Fin 2) - 0 = 1 := by decide
  have f1 : (1 : Fin 2) - 1 = 0 := by decide
  have n01 : ¬ ((0 : Fin 2) = 1) := by decide
  have n10 : ¬ ((1 : Fin 2) = 0) := by decide
  have uσ : ∀ s, σ a = s → Function.update σ a s = σ := fun s hs => by
    rw [← hs, Function.update_eq_self]
  have uτ : ∀ s, τ b = s → Function.update τ b s = τ := fun s hs => by
    rw [← hs, Function.update_eq_self]
  have h1 := pull_mul e φ σ σ τ τ rfl
  have h2 := pull_mul_neg e φ σ (Function.update σ a (1 - σ a)) τ
    (Function.update τ b (1 - τ b)) (sg_flip b τ)
  simp only [isv, upv]
  rcases two (σ a) with ha | ha <;> rcases two (τ b) with hb | hb
  · rw [swap_lr e a b σ τ (ha.trans hb.symm)]
    simp only [ha, hb, f0, f1, n01, n10, ite_true, ite_false, uσ 0 ha, uτ 0 hb,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, mul_one, add_zero,
      zero_add] at h1 h2 ⊢
    linear_combination (-(1 / 2 : ℂ)) * h1 - (1 / 2 : ℂ) * h2
  · simp only [ha, hb, f0, f1, n01, n10, ite_true, ite_false,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  · simp only [ha, hb, f0, f1, n01, n10, ite_true, ite_false,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  · rw [swap_lr e a b σ τ (ha.trans hb.symm)]
    simp only [ha, hb, f0, f1, n01, n10, ite_true, ite_false, uσ 1 ha, uτ 1 hb,
      Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, mul_one, add_zero,
      zero_add] at h1 h2 ⊢
    linear_combination (-(1 / 2 : ℂ)) * h1 - (1 / 2 : ℂ) * h2

omit e in
private lemma pf_symm (x y : V) : pf φ x y = pf φ y x := by
  unfold pf
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [swapSpin_symm x y]
  by_cases h : ω x = ω y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma sum_halves (F : V → ℂ) :
    ∑ v, F v = ∑ a, F (e (Sum.inl a)) + ∑ b, F (e (Sum.inr b)) := by
  rw [← Equiv.sum_comp e F, Fintype.sum_sum_type]

end bonds

/-- The total energy, bond by bond. -/
private lemma total_eq {X V : Type*} [DecidableEq X] [Fintype V] [DecidableEq V]
    (R : X → X → Prop) [DecidableRel R] (D : X → Prop) [DecidablePred D] (A B : Finset X)
    (e : A ⊕ B ≃ V) (S : V → V → Prop) [DecidableRel S]
    (h1 : ∀ a a' : A, S (e (Sum.inl a)) (e (Sum.inl a')) ↔ R a.1 a'.1)
    (h2 : ∀ b b' : B, S (e (Sum.inr b)) (e (Sum.inr b')) ↔ R b.1 b'.1)
    (h3 : ∀ (a : A) (b : B), S (e (Sum.inl a)) (e (Sum.inr b)) ↔ a.1 = b.1 ∧ D a.1)
    (h4 : ∀ (a : A) (b : B), S (e (Sum.inr b)) (e (Sum.inl a)) ↔ a.1 = b.1 ∧ D a.1)
    (φ : (V → Fin 2) → ℂ) :
    (∑ x, ∑ y, if S x y then pf φ x y else 0).re = hh R D A B (pull e φ) := by
  have hre : ∀ (p : Prop) [Decidable p] (z : ℂ),
      (if p then z else 0).re = if p then z.re else 0 := fun p _ z => by
    split_ifs
    · rfl
    · rfl
  have q1 : ∀ a : A, ∑ y, (if S (e (Sum.inl a)) y then pf φ (e (Sum.inl a)) y else 0) =
      (∑ a' : A, if R a.1 a'.1 then lb (pull e φ) a a' else 0) +
        ∑ b : B, if a.1 = b.1 ∧ D a.1 then cr (pull e φ) a b else 0 := fun a => by
    rw [sum_halves e]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a' _ => ?_)
      (Finset.sum_congr rfl fun b _ => ?_)
    · exact if_congr (h1 a a') (pf_ll e φ a a') rfl
    · exact if_congr (h3 a b) (pf_lr e φ a b) rfl
  have q2 : ∀ b : B, ∑ y, (if S (e (Sum.inr b)) y then pf φ (e (Sum.inr b)) y else 0) =
      (∑ a : A, if a.1 = b.1 ∧ D a.1 then cr (pull e φ) a b else 0) +
        ∑ b' : B, if R b.1 b'.1 then rb (pull e φ) b b' else 0 := fun b => by
    rw [sum_halves e]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_)
      (Finset.sum_congr rfl fun b' _ => ?_)
    · exact if_congr (h4 a b) ((pf_symm φ _ _).trans (pf_lr e φ a b)) rfl
    · exact if_congr (h2 b b') (pf_rr e φ b b') rfl
  rw [sum_halves e, Finset.sum_congr rfl fun a _ => q1 a, Finset.sum_congr rfl fun b _ => q2 b,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun (b : B) (a : A) =>
      if a.1 = b.1 ∧ D a.1 then cr (pull e φ) a b else 0)]
  unfold hh
  simp only [Complex.add_re, Complex.re_sum, hre]
  ring

/-! ### Geometry of the reflection -/

section geometry

variable {d L : ℕ} [NeZero L] (j : Fin d) (k : ZMod L)

private lemma refl_self (x : Site d L) : reflectSite d L j k x j = 2 * k - 1 - x j := by
  unfold reflectSite
  rw [Function.update_self]

private lemma refl_ne (x : Site d L) (i : Fin d) (h : i ≠ j) :
    reflectSite d L j k x i = x i := by
  unfold reflectSite
  rw [Function.update_of_ne h]

private lemma refl_refl (x : Site d L) :
    reflectSite d L j k (reflectSite d L j k x) = x := by
  first
    | funext i
      by_cases h : i = j
      · subst h
        rw [refl_self, refl_self]
        ring
      · rw [refl_ne j k _ i h, refl_ne j k _ i h]

private lemma refl_inj {x y : Site d L} (h : reflectSite d L j k x = reflectSite d L j k y) :
    x = y := by
  rw [← refl_refl j k x, h, refl_refl]

private lemma mem_half (x : Site d L) : x ∈ halfTorus d L j k ↔ (x j - k).val < L / 2 := by
  unfold halfTorus
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma val_refl (u : ZMod L) : (-1 - u).val + u.val + 1 = L := by
  have hu : u.val < L := ZMod.val_lt u
  have h1 : ((L - 1 - u.val : ℕ) : ZMod L) = -1 - u := by
    have h2 : (((L - 1 - u.val) + (u.val + 1) : ℕ) : ZMod L) = 0 := by
      have h3 : (L - 1 - u.val) + (u.val + 1) = L := by omega
      rw [h3, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h2
    linear_combination h2
  rw [← h1, ZMod.val_natCast_of_lt (by omega)]
  omega

private lemma refl_not_mem (x : Site d L) (hx : x ∈ halfTorus d L j k) :
    reflectSite d L j k x ∉ halfTorus d L j k := by
  first
    | rw [mem_half] at hx ⊢
      rw [refl_self]
      have h1 : 2 * k - 1 - x j - k = -1 - (x j - k) := by ring
      have h2 := val_refl (x j - k)
      rw [h1]
      omega

private lemma adj_iff (x y : Site d L) : (torusGraph d L).Adj x y ↔
    x ≠ y ∧ ∃ i : Fin d, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1 := Iff.rfl

private lemma refl_step (x : Site d L) (i : Fin d) (h : i ≠ j) :
    reflectSite d L j k (x + Pi.single i 1) = reflectSite d L j k x + Pi.single i 1 := by
  first
    | funext t
      by_cases ht : t = j
      · subst ht
        rw [Pi.add_apply, refl_self, refl_self, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h)]
        ring
      · rw [Pi.add_apply, refl_ne j k _ t ht, refl_ne j k _ t ht, Pi.add_apply]

private lemma refl_step_self (x : Site d L) :
    reflectSite d L j k x = reflectSite d L j k (x + Pi.single j 1) + Pi.single j 1 := by
  first
    | funext t
      by_cases ht : t = j
      · subst ht
        rw [Pi.add_apply, refl_self, refl_self, Pi.add_apply, Pi.single_eq_same]
        ring
      · rw [Pi.add_apply, refl_ne j k _ t ht, refl_ne j k _ t ht, Pi.add_apply,
          Pi.single_eq_of_ne ht]
        ring

private lemma adj_refl_of (x y : Site d L) (h : (torusGraph d L).Adj x y) :
    (torusGraph d L).Adj (reflectSite d L j k x) (reflectSite d L j k y) := by
  rw [adj_iff] at h ⊢
  obtain ⟨hne, i, hi⟩ := h
  refine ⟨fun h' => hne (refl_inj j k h'), i, ?_⟩
  by_cases hij : i = j
  · subst hij
    rcases hi with hi | hi
    · right
      rw [hi]
      exact refl_step_self i k x
    · left
      rw [hi]
      exact refl_step_self i k y
  · rcases hi with hi | hi
    · left
      rw [hi]
      exact refl_step j k x i hij
    · right
      rw [hi]
      exact refl_step j k y i hij

private lemma adj_refl_iff (x y : Site d L) :
    (torusGraph d L).Adj (reflectSite d L j k x) (reflectSite d L j k y) ↔
      (torusGraph d L).Adj x y := by
  refine ⟨fun h => ?_, adj_refl_of j k x y⟩
  have h' := adj_refl_of j k _ _ h
  rwa [refl_refl, refl_refl] at h'

private lemma half_eq (hL : 4 ∣ L) (u v : ZMod L) (hu : u.val < L / 2) (hv : v.val < L / 2)
    (h : u + v = 0 ∨ u + v + 2 = 0) : u = v := by
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have cu : ((u.val : ℕ) : ZMod L) = u := ZMod.natCast_zmod_val u
  have cv : ((v.val : ℕ) : ZMod L) = v := ZMod.natCast_zmod_val v
  apply ZMod.val_injective L
  obtain ⟨m, hm⟩ := hL
  rcases h with h | h
  · have h1 : ((u.val + v.val : ℕ) : ZMod L) = 0 := by
      rw [Nat.cast_add, cu, cv, h]
    have h2 : L ∣ u.val + v.val := (ZMod.natCast_eq_zero_iff _ _).1 h1
    rcases Nat.eq_zero_or_pos (u.val + v.val) with h3 | h3
    · omega
    · have h4 := Nat.le_of_dvd h3 h2
      omega
  · have h1 : ((u.val + v.val + 2 : ℕ) : ZMod L) = 0 := by
      rw [Nat.cast_add, Nat.cast_add, cu, cv, Nat.cast_ofNat, h]
    have h2 : L ∣ u.val + v.val + 2 := (ZMod.natCast_eq_zero_iff _ _).1 h1
    have h4 := Nat.le_of_dvd (by omega) h2
    omega

private lemma cross_eq (hL : 4 ∣ L) (x y : Site d L) (hx : x ∈ halfTorus d L j k)
    (hy : y ∈ halfTorus d L j k) (h : (torusGraph d L).Adj x (reflectSite d L j k y)) :
    x = y := by
  rw [adj_iff] at h
  obtain ⟨-, i, hi⟩ := h
  by_cases hij : i = j
  · subst hij
    have hoff : ∀ t, t ≠ i → x t = y t := by
      intro t ht
      rcases hi with hi | hi
      · have h1 := congrFun hi t
        rw [refl_ne i k _ t ht, Pi.add_apply, Pi.single_eq_of_ne ht, add_zero] at h1
        exact h1.symm
      · have h1 := congrFun hi t
        rw [Pi.add_apply, refl_ne i k _ t ht, Pi.single_eq_of_ne ht, add_zero] at h1
        exact h1
    have hon : x i - k = y i - k := by
      refine half_eq hL _ _ ((mem_half i k x).1 hx) ((mem_half i k y).1 hy) ?_
      rcases hi with hi | hi
      · right
        have h1 := congrFun hi i
        rw [refl_self, Pi.add_apply, Pi.single_eq_same] at h1
        linear_combination -h1
      · left
        have h1 := congrFun hi i
        rw [Pi.add_apply, refl_self, Pi.single_eq_same] at h1
        linear_combination h1
    funext t
    by_cases ht : t = i
    · subst ht
      exact sub_left_injective hon
    · exact hoff t ht
  · exfalso
    have h1 : reflectSite d L j k y j = x j := by
      rcases hi with hi | hi
      · have h1 := congrFun hi j
        rwa [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), add_zero] at h1
      · have h1 := congrFun hi j
        rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), add_zero] at h1
        exact h1.symm
    refine refl_not_mem j k y hy ?_
    rw [mem_half, h1]
    exact (mem_half j k x).1 hx

private lemma cross_iff (hL : 4 ∣ L) (x y : Site d L) (hx : x ∈ halfTorus d L j k)
    (hy : y ∈ halfTorus d L j k) :
    (torusGraph d L).Adj x (reflectSite d L j k y) ↔
      x = y ∧ (torusGraph d L).Adj x (reflectSite d L j k x) := by
  constructor
  · intro h
    have hxy := cross_eq j k hL x y hx hy h
    refine ⟨hxy, ?_⟩
    rw [← hxy] at h
    exact h
  · rintro ⟨hxy, h⟩
    rw [← hxy]
    exact h

/-- The sites of `glueHalves A B` as a disjoint union. -/
private def glueFun (A B : Finset (Site d L)) : A ⊕ B → glueHalves d L j k A B
  | Sum.inl a => ⟨a.1, Finset.mem_union_left _ a.2⟩
  | Sum.inr b => ⟨reflectSite d L j k b.1,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.2)⟩

private lemma glueFun_bij (A B : Finset (Site d L)) (hA : A ⊆ halfTorus d L j k)
    (hB : B ⊆ halfTorus d L j k) : Function.Bijective (glueFun j k A B) := by
  first
    | constructor
      · rintro (a | b) (a' | b') h
        · have h0 := congrArg (fun z : glueHalves d L j k A B => z.1) h
          have h1 : a.1 = a'.1 := h0
          rw [Subtype.ext h1]
        · have h1 : a.1 = reflectSite d L j k b'.1 := congrArg Subtype.val h
          exact absurd (h1 ▸ hA a.2) (refl_not_mem j k b'.1 (hB b'.2))
        · have h1 : reflectSite d L j k b.1 = a'.1 := congrArg Subtype.val h
          exact absurd (h1.symm ▸ hA a'.2) (refl_not_mem j k b.1 (hB b.2))
        · have h1 : reflectSite d L j k b.1 = reflectSite d L j k b'.1 := congrArg Subtype.val h
          rw [Subtype.ext (refl_inj j k h1)]
      · rintro ⟨x, hx⟩
        rcases Finset.mem_union.1 hx with h | h
        · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
          exact ⟨Sum.inr ⟨y, hy⟩, Subtype.ext hyx⟩

private def glueEquiv (A B : Finset (Site d L)) (hA : A ⊆ halfTorus d L j k)
    (hB : B ⊆ halfTorus d L j k) : A ⊕ B ≃ glueHalves d L j k A B :=
  Equiv.ofBijective (glueFun j k A B) (glueFun_bij j k A B hA hB)

private lemma glue_total (hL : 4 ∣ L) (A B : Finset (Site d L)) (hA : A ⊆ halfTorus d L j k)
    (hB : B ⊆ halfTorus d L j k) (φ : (glueHalves d L j k A B → Fin 2) → ℂ) :
    (∑ x : glueHalves d L j k A B, ∑ y : glueHalves d L j k A B,
      if (torusGraph d L).Adj x.1 y.1 then pf φ x y else 0).re =
      hh (torusGraph d L).Adj (fun x => (torusGraph d L).Adj x (reflectSite d L j k x)) A B
        (pull (glueEquiv j k A B hA hB) φ) := by
  first
    | refine total_eq (torusGraph d L).Adj
        (fun x => (torusGraph d L).Adj x (reflectSite d L j k x)) A B (glueEquiv j k A B hA hB)
        (fun x y : glueHalves d L j k A B => (torusGraph d L).Adj x.1 y.1) ?_ ?_ ?_ ?_ φ
      · intro a a'
        exact Iff.rfl
      · intro b b'
        exact adj_refl_iff j k b.1 b'.1
      · intro a b
        exact cross_iff j k hL a.1 b.1 (hA a.2) (hB b.2)
      · intro a b
        exact (SimpleGraph.adj_comm _ _ _).trans (cross_iff j k hL a.1 b.1 (hA a.2) (hB b.2))

end geometry

/-! ### Inner products as finite sums -/

private lemma inner_eq {ι : Type*} [Fintype ι] (φ χ : EuclideanSpace ℂ ι) :
    ⟪φ, χ⟫_ℂ = ∑ i, (starRingEnd ℂ) (φ i) * χ i := by
  first
    | rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => RCLike.inner_apply' (φ i) (χ i)

private lemma norm_one_iff {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℂ ι) :
    ‖φ‖ = 1 ↔ ∑ i, (starRingEnd ℂ) (φ i) * φ i = 1 := by
  first
    | have h0 : ∑ i, (starRingEnd ℂ) (φ i) * φ i = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [h0]
      constructor
      · intro h
        rw [h, one_pow, Complex.ofReal_one]
      · intro h
        have h1 : ‖φ‖ ^ 2 = 1 := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg φ) two_ne_zero).1 h1

private lemma exists_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (i0 : ι) :
    ∃ φ : EuclideanSpace ℂ ι, ‖φ‖ = 1 := by
  first
    | refine ⟨WithLp.toLp 2 (fun i => if i = i0 then 1 else 0), ?_⟩
      rw [norm_one_iff, Finset.sum_eq_single i0]
      · show (starRingEnd ℂ) (if i0 = i0 then (1 : ℂ) else 0) * (if i0 = i0 then (1 : ℂ) else 0) = 1
        rw [ite_eq_left rfl, map_one, one_mul]
      · intro i _ hi
        show (starRingEnd ℂ) (if i = i0 then (1 : ℂ) else 0) * (if i = i0 then (1 : ℂ) else 0) = 0
        rw [ite_eq_right hi, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h

private lemma inner_sing {V : Type*} [Fintype V] [DecidableEq V] (x y : V) (φ : SpinVec V) :
    ⟪φ, spinSinglet x y φ⟫_ℂ = pf (fun ω => φ ω) x y := by
  first
    | rw [inner_eq]
      rfl

private lemma inner_exchange (d L : ℕ) [NeZero L] (S : Finset (Site d L)) (φ : SpinVec S) :
    ⟪φ, spinExchangeOp d L S φ⟫_ℂ = (1 / 2 : ℂ) * ∑ x : S, ∑ y : S,
      if (torusGraph d L).Adj x.1 y.1 then pf (fun ω => φ ω) x y else 0 := by
  first
    | have h1 : ∀ x y : S, ⟪φ, (if (torusGraph d L).Adj x.1 y.1 then spinSinglet x y else 0 :
          Module.End ℂ (SpinVec S)) φ⟫_ℂ =
          if (torusGraph d L).Adj x.1 y.1 then pf (fun ω => φ ω) x y else 0 := by
        intro x y
        by_cases h : (torusGraph d L).Adj x.1 y.1
        · rw [ite_eq_left h, ite_eq_left h]
          exact inner_sing x y φ
        · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply, inner_zero_right]
      unfold spinExchangeOp
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum, h1]

private lemma bdd_exchange (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    BddAbove {r : ℝ | ∃ φ : SpinVec S, ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re} := by
  first
    | refine ⟨‖LinearMap.toContinuousLinearMap (spinExchangeOp d L S)‖, ?_⟩
      rintro r ⟨φ, hφ, rfl⟩
      have h1 : (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re ≤ ‖⟪φ, spinExchangeOp d L S φ⟫_ℂ‖ :=
        Complex.re_le_norm _
      have h2 : ‖⟪φ, spinExchangeOp d L S φ⟫_ℂ‖ ≤ ‖φ‖ * ‖spinExchangeOp d L S φ‖ :=
        norm_inner_le_norm _ _
      have h3 : ‖spinExchangeOp d L S φ‖ ≤
          ‖LinearMap.toContinuousLinearMap (spinExchangeOp d L S)‖ * ‖φ‖ :=
        (LinearMap.toContinuousLinearMap (spinExchangeOp d L S)).le_opNorm φ
      rw [hφ, one_mul] at h2
      rw [hφ, mul_one] at h3
      linarith

private lemma energy_eq {d L : ℕ} [NeZero L] (j : Fin d) (k : ZMod L) (hL : 4 ∣ L)
    (A B : Finset (Site d L)) (hA : A ⊆ halfTorus d L j k) (hB : B ⊆ halfTorus d L j k)
    (φ : SpinVec (glueHalves d L j k A B)) :
    (⟪φ, spinExchangeOp d L (glueHalves d L j k A B) φ⟫_ℂ).re = (1 / 2 : ℝ) *
      hh (torusGraph d L).Adj (fun x => (torusGraph d L).Adj x (reflectSite d L j k x)) A B
        (pull (glueEquiv j k A B hA hB) (fun ω => φ ω)) := by
  first
    | rw [inner_exchange, half_re, glue_total j k hL A B hA hB]

private lemma energy_le {d L : ℕ} [NeZero L] (j : Fin d) (k : ZMod L) (hL : 4 ∣ L)
    (A : Finset (Site d L)) (hA : A ⊆ halfTorus d L j k)
    (ψ : (A → Fin 2) → (A → Fin 2) → ℂ) (hψ : gf ψ one1 id one1 id = 1) :
    (1 / 2 : ℝ) *
      hh (torusGraph d L).Adj (fun x => (torusGraph d L).Adj x (reflectSite d L j k x)) A A ψ ≤
      spinExchangeMax d L (glueHalves d L j k A A) := by
  first
    | obtain ⟨φ, hφ⟩ := pull_surj (glueEquiv j k A A hA hA) ψ
      have hn : ‖(WithLp.toLp 2 φ : SpinVec (glueHalves d L j k A A))‖ = 1 := by
        rw [norm_one_iff]
        rw [← hφ, pull_norm] at hψ
        exact hψ
      have he : (⟪(WithLp.toLp 2 φ : SpinVec (glueHalves d L j k A A)),
          spinExchangeOp d L (glueHalves d L j k A A) (WithLp.toLp 2 φ)⟫_ℂ).re = (1 / 2 : ℝ) *
          hh (torusGraph d L).Adj (fun x => (torusGraph d L).Adj x (reflectSite d L j k x)) A A ψ := by
        rw [← hφ]
        exact energy_eq j k hL A A hA hA (WithLp.toLp 2 φ)
      unfold spinExchangeMax
      exact le_csSup (bdd_exchange d L _) ⟨WithLp.toLp 2 φ, hn, he.symm⟩

private lemma orth_mf {α : Type*} [Fintype α] {n : ℕ} (u : Fin n → EuclideanSpace ℂ α)
    (hu : Orthonormal ℂ u) (i l : Fin n) :
    mf (fun a => u i a) one1 id (fun a => u l a) = if i = l then 1 else 0 := by
  first
    | rw [← (orthonormal_iff_ite.1 hu) i l, inner_eq]
      unfold mf
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [one1, id, Complex.ofReal_one, mul_one]

/-- Reflection positivity with holes on pure spin space `SpinVec S`:
`A_spin(S_-, S_+) ≤ (1/2) A_spin(S_-, S_-) + (1/2) A_spin(S_+, S_+)`. -/
theorem spin_reflection_positivity (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (j : Fin d) (k : ZMod L) (Sminus Splus : Finset (Site d L))
    (hminus : Sminus ⊆ halfTorus d L j k) (hplus : Splus ⊆ halfTorus d L j k) :
    spinExchangeMax d L (glueHalves d L j k Sminus Splus) ≤
      (1 / 2 : ℝ) * spinExchangeMax d L (glueHalves d L j k Sminus Sminus) +
        (1 / 2 : ℝ) * spinExchangeMax d L (glueHalves d L j k Splus Splus) := by
  first
    | have hne : {r : ℝ | ∃ φ : SpinVec (glueHalves d L j k Sminus Splus), ‖φ‖ = 1 ∧
          r = (⟪φ, spinExchangeOp d L (glueHalves d L j k Sminus Splus) φ⟫_ℂ).re}.Nonempty := by
        obtain ⟨φ, hφ⟩ := exists_unit (ι := glueHalves d L j k Sminus Splus → Fin 2) (fun _ => 0)
        exact ⟨_, φ, hφ, rfl⟩
      have key : ∀ r ∈ {r : ℝ | ∃ φ : SpinVec (glueHalves d L j k Sminus Splus), ‖φ‖ = 1 ∧
          r = (⟪φ, spinExchangeOp d L (glueHalves d L j k Sminus Splus) φ⟫_ℂ).re},
          r ≤ (1 / 2 : ℝ) * spinExchangeMax d L (glueHalves d L j k Sminus Sminus) +
            (1 / 2 : ℝ) * spinExchangeMax d L (glueHalves d L j k Splus Splus) := by
        rintro r ⟨φ, hφ, rfl⟩
        obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = pull (glueEquiv j k Sminus Splus hminus hplus) (fun ω => φ ω) :=
          ⟨_, rfl⟩
        have he : (⟪φ, spinExchangeOp d L (glueHalves d L j k Sminus Splus) φ⟫_ℂ).re = (1 / 2 : ℝ) *
            hh (torusGraph d L).Adj (fun x => (torusGraph d L).Adj x (reflectSite d L j k x))
              Sminus Splus ψ := by
          rw [hψ]
          exact energy_eq j k hL Sminus Splus hminus hplus φ
        refine he.le.trans ?_
        have hn : gf ψ one1 id one1 id = 1 := by
          rw [hψ, pull_norm]
          exact (norm_one_iff φ).1 hφ
        have hn' : ‖(WithLp.toLp 2 (fun p : (Sminus → Fin 2) × (Splus → Fin 2) => ψ p.1 p.2) :
            EuclideanSpace ℂ ((Sminus → Fin 2) × (Splus → Fin 2)))‖ = 1 := by
          rw [norm_one_iff, Fintype.sum_prod_type, ← hn]
          unfold gf
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
          show (starRingEnd ℂ) (ψ σ τ) * ψ σ τ =
            (starRingEnd ℂ) (ψ σ τ) * ((one1 σ : ℂ) * (one1 τ : ℂ)) * ψ σ τ
          simp only [one1, Complex.ofReal_one, mul_one]
        obtain ⟨n, s, u, w, hs, hsum, hu, hw, hdec⟩ := exists_schmidt_decomposition _ hn'
        obtain ⟨ψm, ψp, m1, m2, h1, h2, h3, h4, h5, h6, h7⟩ :=
          mirror s (fun i a => u i a) (fun i b => w i b) ψ (fun a b => hdec a b) hs hsum
            (orth_mf u hu) (orth_mf w hw)
        have hm := main_ineq (torusGraph d L).Adj
          (fun x => (torusGraph d L).Adj x (reflectSite d L j k x)) Sminus Splus ψ ψm ψp
          h1 h2 h3 h4 h5 h6 h7
        have b1 := energy_le j k hL Sminus hminus ψm m1
        have b2 := energy_le j k hL Splus hplus ψp m2
        linarith
      exact csSup_le hne key

end StrongExchangeTJ

end
