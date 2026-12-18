import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExplanatoryWhen
open Catalog

/- SOURCE: Eruvin 81b:17–20.
MODELING: Compare Rabbi Yehoshua ben Levi's explanation of the formula with the inference of disagreement from a ruling. No adoption of either argument beyond the question. -/

def explains (p : Person) (wording : Prop) (dispute : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (wording → ¬dispute)

def inference (ruling : Prop) (dispute : Prop) := ruling → dispute

def attribution17 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "הלכה", "מכלל", "דפליגי", "והאמר", "ר'", "יהושע", "בן", "לוי", "כל", "מקום", "שאמר", "ר'", "יהודה", "אימתי", "ובמה", "במשנתנו", "אינו", "אלא", "לפרש", "דברי", "חכמים"]
def attribution20 : List String := ["והאמר", "רב", "שיזבי", "אמר", "רב", "חסדא", "זאת", "אומרת", "חלוקין", "עליו", "חביריו", "על", "רבי", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((attribution17.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((attribution17.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution17.drop 19).take 2 = ["ר'", "יהודה"]) else
  if p = «rav-sheizvi» then decide ((attribution20.drop 1).take 2 = ["רב", "שיזבי"]) else
  if p = «rav-chisda» then decide ((attribution20.drop 4).take 2 = ["רב", "חסדא"]) else
  false

theorem incompatibleSignals (wording : Prop) (ruling : Prop) (dispute : Prop) : (participant «rav-aha-b-rava» = true ∧
     participant «rav-ashi» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-sheizvi» = true ∧
     participant «rav-chisda» = true) ∧
    (explains «rabbi-yehoshua-b-levi» wording dispute → inference ruling dispute → ¬(wording ∧ ruling)) := by
  refine ⟨by decide, ?_⟩
  unfold explains inference at *
  grind

theorem whichSignalMustFail (wording : Prop) (ruling : Prop) (dispute : Prop) : (participant «rav-aha-b-rava» = true ∧
     participant «rav-ashi» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-sheizvi» = true ∧
     participant «rav-chisda» = true) ∧
    (wording → ruling → (explains «rabbi-yehoshua-b-levi» wording dispute ↔ ¬inference ruling dispute)) := by
  refine ⟨by decide, ?_⟩
  unfold explains inference at *
  grind

end Talmud.ExplanatoryWhen
