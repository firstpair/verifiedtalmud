import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 12b:8-9. Rabbi responds to reuse of the High Priest’s linen clothing with both the belt and the descent in sanctity.
MODEL: Represent only the two objections, leaving any separate restrictions untested.
-/
namespace Talmud.GarmentObjections
open Catalog

def test (v : Person) (belt lower : Prop) := v=«rabi» ∧ (¬belt ∨ lower)

theorem repair (b l : Prop) (_h : test «rabi» b l) :
    (¬test «rabi» True l ↔ ¬l) ∧ (¬test «rabi» b False ↔ b) := by
  simp [test] at * <;> grind

theorem independent (b l : Prop) :
    test «rabi» True l ∧ test «rabi» b False ↔ ¬b ∧ l := by
  simp [test] at * <;> grind

end Talmud.GarmentObjections
