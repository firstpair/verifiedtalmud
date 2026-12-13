import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 34a:9. Rabbi Yohanan challenges Reish Lakish with the waiting period for disqualified bird offerings.
MODEL: Compare possible clearance of impurity c with an intrinsic defect d. Assume that possible clearance explains waiting and allow an independent reason r to test the force of the objection. Do not anticipate the next folio.
-/
namespace Talmud.BirdDelayObjection
open Catalog

def test (v w : Person) (d c r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-shimon-b-lakish» ∧ ((¬d ∧ c) ∨ r)

theorem criterion (c r : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» False c r ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» True c r ↔ c ∧ ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (d c : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» d c True ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» d c False ↔ d ∨ ¬c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.BirdDelayObjection
