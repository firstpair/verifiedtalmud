import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InaugurationLoaves
open Catalog

/- SOURCE: Menachot 78a:7–9.
MODELING: Distinguish the proposed unique reading of the oil phrase reported by Rav Hisda from the analogy between anointing and inauguration. Transfer denotes acceptance of that analogy. -/

def first (p : Person) (oilUnique : Prop) (scalded : Prop) := p=«rav-chisda» ∧ (oilUnique → scalded)

def second (anointing : Prop) (transfer : Prop) (scalded : Prop) := anointing ∧ transfer → scalded

def attribution7 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רב", "חסדא", "אמר", "רב", "חמא", "בר", "גוריא", "דאמר", "קרא", "(ויקרא", "ח,", "כו)", "ומסל", "המצות", "אשר", "לפני", "ה'", "לקח", "חלת", "מצה", "אחת", "וחלת", "לחם", "שמן", "אחת", "ורקיק", "אחד", "בשלמא", "חלות", "חלות", "רקיק", "רקיק", "שמן", "מאי", "נינהו", "לאו", "רבוכה"]
def attribution8 : List String := ["מתקיף", "לה", "רב", "אויא", "אימא", "אנתא", "דמשחא", "אלא", "כדדרש", "רב", "נחמן", "בר", "רב", "חסדא", "משמיה", "דרבי", "טבלא", "(ויקרא", "ו,", "יג)", "זה", "קרבן", "אהרן", "ובניו", "אשר", "יקריבו", "לה'", "ביום", "המשח", "אותו"]

def participant (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((attribution7.drop 8).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  if p = «rav-avya» then decide ((attribution8.drop 2).take 2 = ["רב", "אויא"]) else
  if p = «rav-nahman-b-hisda» then decide ((attribution8.drop 9).take 5 = ["רב", "נחמן", "בר", "רב", "חסדא"]) else
  if p = «rabbi-tavla» then decide ((attribution8.drop 15).take 2 = ["דרבי", "טבלא"]) else
  if p = «aaron» then decide ((attribution8.drop 22).take 1 = ["אהרן"]) else
  false

theorem independentSupport (oilUnique : Prop) (anointing : Prop) (transfer : Prop) (scalded : Prop) : (participant «rav-hama-b-gurya» = true ∧
     participant «rav-avya» = true ∧
     participant «rav-nahman-b-hisda» = true ∧
     participant «rabbi-tavla» = true ∧
     participant «aaron» = true) ∧
    (¬oilUnique → anointing → transfer → second anointing transfer scalded → scalded ∧ first «rav-chisda» oilUnique scalded) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

theorem costOfDenial (oilUnique : Prop) (anointing : Prop) (transfer : Prop) (scalded : Prop) : (participant «rav-hama-b-gurya» = true ∧
     participant «rav-avya» = true ∧
     participant «rav-nahman-b-hisda» = true ∧
     participant «rabbi-tavla» = true ∧
     participant «aaron» = true) ∧
    (first «rav-chisda» oilUnique scalded → second anointing transfer scalded → ¬scalded → ¬oilUnique ∧ (¬anointing ∨ ¬transfer)) := by
  refine ⟨by decide, ?_⟩
  unfold first second at *
  grind

end Talmud.InaugurationLoaves
