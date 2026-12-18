import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HaughtinessInference
open Catalog

/- SOURCE: Pesachim 66b:6.
MODELING: Formalize Rav's conditionals illustrated by Hillel and Deborah. Keep the losses distinct and avoid treating them as proof of a cause. -/

def rule (p : Person) (boasts : Prop) (wise : Prop) (prophet : Prop) (wisdomLost : Prop) (prophecyLost : Prop) := p=rav ∧ (boasts ∧ wise → wisdomLost) ∧ (boasts ∧ prophet → prophecyLost)

def attribution6 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כל", "המתיהר", "אם", "חכם", "הוא", "חכמתו", "מסתלקת", "ממנו", "אם", "נביא", "הוא", "נבואתו", "מסתלקת", "ממנו", "אם", "חכם", "הוא", "חכמתו", "מסתלקת", "ממנו", "מהלל", "דאמר", "מר", "התחיל", "מקנטרן", "בדברים", "וקאמר", "להו", "הלכה", "זו", "שמעתי", "ושכחתי", "אם", "נביא", "הוא", "נבואתו", "מסתלקת", "ממנו", "מדבורה", "דכתיב", "(שופטים", "ה,", "ז)", "חדלו", "פרזון", "בישראל", "חדלו", "עד", "שקמתי", "דבורה", "שקמתי", "אם", "בישראל", "וגו'", "וכתיב", "(שופטים", "ה,", "יב)", "עורי", "עורי", "דבורה", "עורי", "עורי", "דברי", "שיר", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution6.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «hillel» then decide ((attribution6.drop 25).take 1 = ["מהלל"]) else
  if p = «deborah» then decide ((attribution6.drop 43).take 1 = ["מדבורה"]) else
  false

theorem survivingAbility (boasts : Prop) (wise : Prop) (prophet : Prop) (wisdomLost : Prop) (prophecyLost : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «hillel» = true ∧
     participant «deborah» = true) ∧
    (rule rav boasts wise prophet wisdomLost prophecyLost → (wise ∧ ¬wisdomLost) ∨ (prophet ∧ ¬prophecyLost) → ¬boasts) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

theorem jointCase (boasts : Prop) (wise : Prop) (prophet : Prop) (wisdomLost : Prop) (prophecyLost : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «hillel» = true ∧
     participant «deborah» = true) ∧
    (wise → prophet → (rule rav boasts wise prophet wisdomLost prophecyLost ↔ (boasts → wisdomLost ∧ prophecyLost))) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

end Talmud.HaughtinessInference
