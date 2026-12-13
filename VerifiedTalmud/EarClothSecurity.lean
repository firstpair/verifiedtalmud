import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 65a:6. The discussion reconciles Rabbi Yohanan’s practice with Rami bar Yehezkel’s tie requirement through tight fit.
MODEL: Compare unconditional tying with the proposed exception when the cloth fits securely.
-/
namespace Talmud.EarClothSecurity
open Catalog

def test (v w : Person) (r e t : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rami-b-yechezkel» ∧ (e ∨ r ∧ t)

theorem criterion (e t : Prop) :
    test «rabbi-yochanan-b-napacha» «rami-b-yechezkel» True e t ∧ ¬test «rabbi-yochanan-b-napacha» «rami-b-yechezkel» False e t ↔ ¬e ∧ t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rami-b-yechezkel»] at * <;> grind

theorem boundary (r t : Prop) :
    test «rabbi-yochanan-b-napacha» «rami-b-yechezkel» r True t ∧ ¬test «rabbi-yochanan-b-napacha» «rami-b-yechezkel» r False t ↔ ¬r ∨ ¬t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rami-b-yechezkel»] at * <;> grind

end Talmud.EarClothSecurity
