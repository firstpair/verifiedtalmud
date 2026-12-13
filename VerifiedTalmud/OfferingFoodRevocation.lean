import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 52a:23-24. Rabbi Yohanan asks Rabbi Yannai about revoking an offering’s impurity, distinguishing vessels from food.
MODEL: Model only the two classes compared. Access to immersion is sufficient in the vessel argument, while a further principle extending revocation to food is left open.
-/
namespace Talmud.OfferingFoodRevocation
open Catalog

def test (v w : Person) (i e : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yannai» ∧ (i ∨ e)

theorem criterion (i : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yannai» i True ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yannai» i False ↔ ¬i := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

theorem boundary (e f : Prop) :
    ((test «rabbi-yochanan-b-napacha» «rabbi-yannai» True e ↔ test «rabbi-yochanan-b-napacha» «rabbi-yannai» True f) ∧ (test «rabbi-yochanan-b-napacha» «rabbi-yannai» False e ↔ test «rabbi-yochanan-b-napacha» «rabbi-yannai» False f)) ↔ (e ↔ f) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

end Talmud.OfferingFoodRevocation
