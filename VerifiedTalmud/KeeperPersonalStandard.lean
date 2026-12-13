import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:1:12. Rabbi Abbahu reports Rabbi Yohanan’s distinction between adequate ordinary guarding and personal assessment of the paid keeper.
MODEL: Compare the stated grounds for exemption. Mark ordinary diligence d, personal adequacy p and a switch e for the paid case. Do not substitute another keeper’s hypothetical ability.
-/
namespace Talmud.KeeperPersonalStandard
open Catalog

def test (v w : Person) (d p e : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((¬e ∧ d) ∨ (e ∧ p))

theorem criterion (d p : Prop) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» d p False ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» d p True ↔ d ∧ ¬p := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d e : Prop) :
    (test «rabbi-abahu» «rabbi-yochanan-b-napacha» d True e ↔ test «rabbi-abahu» «rabbi-yochanan-b-napacha» d False e) ↔ ¬e := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.KeeperPersonalStandard
