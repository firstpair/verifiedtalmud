import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 60b:4-6. One report disputes delayed projections, the revised report instead disputes restoration of walls.
MODEL: Test permission in the original projection dispute and in both revised cases where public space remains. The original account does not rule here on restoration.
-/
namespace Talmud.WallReturnVersions
open Catalog

def test (v : Person) (r w : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬w ∨ v=«rabbi-shimon-b-lakish» ∧ r

theorem criterion (r w : Prop) (_h : w → r) :
    test «rabbi-yochanan-b-napacha» r w ∧ test «rabbi-shimon-b-lakish» r w ↔ r ∧ ¬w := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (r w : Prop) (_h : w → r) :
    (test «rabbi-yochanan-b-napacha» r w ↔ ¬test «rabbi-shimon-b-lakish» r w) ↔ (r ↔ w) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.WallReturnVersions
