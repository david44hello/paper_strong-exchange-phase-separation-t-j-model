-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All
public import StrongExchangeTJ.Proofs.AndersonAndDimer

/-! # Pure Spin-Space Exchange Operator and Maximum Eigenvalue -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

/-- Exchange sum `∑_{⟨x,y⟩ ⊂ S} P_{xy}` acting on the pure spin space `SpinVec S = (ℂ²)^⊗S`. -/
def spinExchangeOp (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    Module.End ℂ (SpinVec S) :=
  (1 / 2 : ℂ) • ∑ x : S, ∑ y : S,
    if (torusGraph d L).Adj x.1 y.1 then spinSinglet x y else 0

/-- Largest eigenvalue `A_spin(S)` of `spinExchangeOp d L S` on `SpinVec S`. -/
def spinExchangeMax (d L : ℕ) [NeZero L] (S : Finset (Site d L)) : ℝ :=
  sSup {r : ℝ | ∃ φ : SpinVec S, ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re}

end StrongExchangeTJ

end
