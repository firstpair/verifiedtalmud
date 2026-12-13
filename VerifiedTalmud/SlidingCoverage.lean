import VerifiedTalmud.Catalog

namespace Talmud.SlidingCoverage
open Catalog
set_option autoImplicit false

def uniformDuty (p : Person) (rich poor poorest : Prop) :=
  p = «rava» ∧ ((rich ∨ poor ∨ poorest) → rich ∧ poor ∧ poorest)

theorem exclusion (x y z : Prop) (h : uniformDuty «rava» x y z) :
    ¬z ↔ ¬x ∧ ¬y := by
  unfold uniformDuty at h
  grind

theorem need_uniformity :
    ∃ x y z : Prop, ¬z ∧ x ∧ y ∧ ¬uniformDuty «rava» x y z := by
  exact ⟨True,True,False,by simp [uniformDuty]⟩

end Talmud.SlidingCoverage
