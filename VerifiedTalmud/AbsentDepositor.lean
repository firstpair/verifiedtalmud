import VerifiedTalmud.Catalog

namespace Talmud.AbsentDepositor
open Catalog
set_option autoImplicit false

/- Transfer an item-specific preservation test to the absentee case. -/
def transfer (reporter source : Person) (lost deposited : Nat → Prop) :=
  reporter = «rav-adda-b-hama» ∧ source = «rav-sheshet» ∧ ∀ x, lost x ↔ deposited x

theorem transport (l d : Nat → Prop)
    (h : transfer «rav-adda-b-hama» «rav-sheshet» l d) (x y : Nat)
    (a : l x) (b : ¬l y) :
    d x ∧ ¬d y ∧ x ≠ y := by
  unfold transfer at h
  grind

theorem uniform_impossible (l d : Nat → Prop)
    (h : transfer «rav-adda-b-hama» «rav-sheshet» l d)
    (a : l 0) (b : ¬l 1) : ¬∃ verdict, ∀ i, d i ↔ verdict := by
  obtain ⟨x,y,_⟩ := transport l d h 0 1 a b
  rintro ⟨v,f⟩
  exact y ((f 1).mpr ((f 0).mp x))

end Talmud.AbsentDepositor
