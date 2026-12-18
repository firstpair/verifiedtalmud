import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BasketBatches
open Catalog

/- SOURCE: Pesachim 48b:2–3.
MODELING: Rav Yosef answers Abaye by Eliezer’s basket combination. In quarter-log units each kefiza has size three. Fix an arbitrary threshold above one batch and assume all loaves in one qualifying basket. -/

def reaches (p : Person) (batches threshold : Nat) := p=Person.eliezer ∧ threshold≤3*batches

def attribution2 : List String := ["אמר", "רב", "יוסף", "הני", "נשי", "דידן", "נהוג", "למיפא", "קפיזא", "קפיזא", "לפיסחא", "א\"ל", "אביי", "מאי", "דעתיך", "לחומרא", "חומרא", "דאתי", "לידי", "קולא", "הוא", "דקא", "מפקע", "לה", "מחלה"]
def attribution3 : List String := ["א\"ל", "דעבדן", "כר'", "אליעזר", "(דתניא)", "רבי", "אליעזר", "אומר", "הרודה", "ונותן", "לסל", "הסל", "מצרפן", "לחלה", "ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אליעזר"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution2.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((attribution2.drop 12).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution3.drop 15).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution3.drop 18).take 1 = ["שמואל"]) else
  false

theorem step (n t : Nat) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «abaye» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (reaches Person.eliezer (n+1) t ∧ ¬reaches Person.eliezer n t ↔ 1≤t-3*n ∧ t-3*n≤3) := by
  refine ⟨by decide, ?_⟩
  unfold reaches at *
  grind

theorem gain (n t : Nat) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «abaye» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (reaches Person.eliezer n t ∧ ¬reaches Person.eliezer 1 t ↔ 3<t ∧ t≤3*n) := by
  refine ⟨by decide, ?_⟩
  unfold reaches at *
  grind

end Talmud.BasketBatches
