import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 52b:5-8. Rav Huna son of Rav Ika reports that Rabbi Shimon ben Elazar’s return requirement is not followed.
MODEL: Compare the location requirement alone for exported wine. The two reports from Rabbi Abbahu are not reconciled.
-/
namespace Talmud.WineAbroad
open Catalog

def test (v : Person) (home removed : Prop) := removed ∧ (v=«rav-huna-b-rav-ika» ∨ home)

theorem contrast (h r : Prop) :
    test «rav-huna-b-rav-ika» h r ∧ ¬test «rabbi-shimon-b-elazar» h r ↔ ¬h ∧ r := by
  simp [test,«rabbi-shimon-b-elazar»,«rav-huna-b-rav-ika»] at * <;> grind

theorem robust (h r : Prop) :
    test «rabbi-shimon-b-elazar» h r ∧ test «rav-huna-b-rav-ika» h r ↔ r ∧ h := by
  simp [test,«rabbi-shimon-b-elazar»,«rav-huna-b-rav-ika»] at * <;> grind

end Talmud.WineAbroad
