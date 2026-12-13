import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 87a:15. Rabbi Yohanan asks whether Rabbi Yose son of Rabbi Yehuda’s disqualification of wine extends to the blemish sanction.
MODEL: Test two readings on otherwise eligible consecrations. The broad reading treats disqualification as a blemish, the narrow also requires an animal. The dilemma is left open.
-/
namespace Talmud.LibationDefectQuestion
open Catalog

def test (v w : Person) (b d a : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yose-b-yehudah» ∧ (d ∧ (b ∨ a))

theorem criterion (d a : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» True d a ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» False d a ↔ d ∧ ¬a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (b d : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» b d True ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» b d False ↔ ¬b ∧ d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.LibationDefectQuestion
