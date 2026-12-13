import VerifiedTalmud.Catalog

namespace Talmud.DeferredOffering
open Catalog
set_option autoImplicit false

def nextUse (f n : Prop) (k : Nat) := ((f → k=0) ∧ (¬f ∧ n → k=1) ∧ (¬f ∧ ¬n → k≥2))

theorem later (f n : Prop) (k : Nat) (x : nextUse f n k) : k≥2 ↔ ¬f ∧ ¬n := by
  unfold nextUse at *
  by_cases a : f <;> by_cases b : n <;> simp [a, b] at * <;> omega

theorem unspecified : nextUse False False 2 ∧ nextUse False False 3 ∧ ¬nextUse False False 1 := by
  unfold nextUse at *
  grind

end Talmud.DeferredOffering
