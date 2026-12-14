import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:2–3. The first flag is Rav’s criterion as reported by Rav Zutra bar Tuviah. The second marks an internal wound. Rabbi Ami places the internal wound from the lip inward. A wound outside that line with no need for assessment meets neither ground. -/
namespace Talmud.WoundNeedingAssessment
open Catalog

def paragraph2 : List String := ["אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "כל", "מכה", "שצריכה", "אומד", "מחללין", "עליה", "את", "השבת", "אמר", "רב", "שמן", "בר", "אבא", "אמר", "ר'", "יוחנן", "והאי", "אישתא", "צמירתא", "כמכה", "של", "חלל", "דמי", "ומחללין", "עליה", "את", "השבת"]
def paragraph3 : List String := ["מהיכן", "מכה", "של", "חלל", "פירש", "רבי", "אמי", "מן", "השפה", "ולפנים", "בעי", "רבי", "אליעזר", "ככי", "ושיני", "מאי", "כיון", "דאקושי", "נינהו", "כמכה", "דבראי", "דמו", "או", "דלמא", "כיון", "דגואי", "קיימי", "כמכה", "של", "חלל", "דמו"]

def words : List String := paragraph2 ++ paragraph3
abbrev desecrate (needsAssessment internal : Bool) := needsAssessment || internal

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 2).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "כל"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 17).take 3 = ["שמן", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 39).take 2 = ["רבי", "אמי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 8 = ["כל", "מכה", "שצריכה", "אומד", "מחללין", "עליה", "את", "השבת"]) ∧
    (desecrate true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a i : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 34).take 4 = ["מהיכן", "מכה", "של", "חלל"] ∧
     (words.drop 41).take 3 = ["מן", "השפה", "ולפנים"]) ∧
    (desecrate a i = false ↔ a = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.WoundNeedingAssessment
