import VerifiedTalmud.Catalog
/-! 64a:3–5. Distinguish the precedence recommendation from the order of service. Count tenures in half-years and keep the reported two-year forecast distinct from actual service. -/
namespace Talmud.DelayedOffice
open Catalog

def plan (preferred first next : Person) (a b : Nat) :=
  preferred = «rav-yosef-b-chiyya» ∧ first = «rabbah-b-nachmani» ∧ next = «rav-yosef-b-chiyya» ∧ a = 44 ∧ b = 5
theorem priority (p x y : Person) (a b : Nat) (h : plan p x y a b) :
    p ≠ x ∧ p = y := by
  rcases h with ⟨rfl,rfl,rfl,_,_⟩; decide
theorem duration (a b : Nat) (h : plan «rav-yosef-b-chiyya» «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b) :
    a+b = 49 ∧ b = 2*2+1 ∧ a = 8*b+4 := by have := h.2.2.2; omega
theorem transition (a b t : Nat) (h : plan «rav-yosef-b-chiyya» «rabbah-b-nachmani» «rav-yosef-b-chiyya» a b) (inRange : t < a+b) :
    (a ≤ t ↔ t ∈ [44,45,46,47,48]) := by
  have := h.2.2.2; simp; omega

end Talmud.DelayedOffice
