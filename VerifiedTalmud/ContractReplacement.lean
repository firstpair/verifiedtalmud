import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContractReplacement
open Catalog
set_option autoImplicit false

def replacement (p : Person) (g m r : Prop) := p=«abaye» ∧ ((g ∧ m → r))

def attribution1 : List String := ["אירכס", "כתובתה", "אתו", "לקמיה", "דרב", "יוסף", "אמר", "להו", "הכי", "אמר", "רב", "יהודה", "אמר", "שמואל", "זו", "דברי", "ר'", "מאיר"]
def attribution2 : List String := ["אבל", "חכמים", "אומרים", "משהא", "אדם", "את", "אשתו", "שתים", "ושלש", "שנים", "בלא", "כתובה", "אמר", "ליה", "אביי", "והא", "אמר", "רב", "נחמן", "אמר", "שמואל", "הלכה", "כרבי", "מאיר", "בגזירותיו", "אי", "הכי", "זיל", "כתוב", "לה"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution1.drop 4).take 2 = ["דרב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution1.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution1.drop 13).take 1 = ["שמואל"]) else
  if p = «rabbi-meir» then decide ((attribution1.drop 16).take 2 = ["ר'", "מאיר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution2.drop 17).take 2 = ["רב", "נחמן"]) else
  false

theorem challenge (g m : Prop) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    (¬replacement «abaye» g m False ↔ g ∧ m) := by
  refine ⟨by decide, ?_⟩
  unfold replacement at *
  grind

theorem limit (g m : Prop) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    ((replacement «abaye» g m True ∧ replacement «abaye» g m False) ↔ ¬g ∨ ¬m) := by
  refine ⟨by decide, ?_⟩
  unfold replacement at *
  grind

end Talmud.ContractReplacement
