import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AppraisalClasses
open Catalog

/- SOURCE: Temurah 33a:8–9.
MODELING: Represent the reported reasoning for Shimon by letting the distinction between good and bad pick out altar dedications. Do not resolve the ensuing textual difficulty. -/

def criterion (p : Person) (altar : Prop) (difference : Prop) := p=rav ∧ (difference ↔ altar)

def screen (p : Person) (difference : Prop) (required : Prop) := p=«shimon-bar-yochai» ∧ (required ↔ difference)

def attribution8 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מ\"ט", "דר\"ש", "דאמר", "קדשי", "מזבח", "היו", "בכלל", "העמדה", "והערכה", "קדשי", "ב\"ה", "לא", "היו", "דאמר", "קרא", "(ויקרא", "כז,", "יב)", "והעריך", "הכהן", "אותה", "בין", "טוב", "ובין", "רע", "איזהו", "דבר", "שחלוק", "בין", "טוב", "ובין", "רע", "הוי", "אומר", "זה", "קדשי", "מזבח", "ואמר", "קרא", "אותה", "למעוטי", "ב\"ה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution8.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem classification (altar : Prop) (difference : Prop) (required : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (criterion rav altar difference → screen «shimon-bar-yochai» difference required → (required ↔ altar)) := by
  refine ⟨by decide, ?_⟩
  unfold criterion screen at *
  grind

theorem countercaseCost (altar : Prop) (difference : Prop) (required : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (required → ¬altar → ¬(criterion rav altar difference ∧ screen «shimon-bar-yochai» difference required)) := by
  refine ⟨by decide, ?_⟩
  unfold criterion screen at *
  grind

end Talmud.AppraisalClasses
