import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 28b:6–7. A true flag marks entering for the sake of study, a false one entering for shelter from rain. Rava permits sages and their students. The model treats their use as use for study. -/
namespace Talmud.ShelterInTheSynagogue
open Catalog

def paragraph6 : List String := ["ואין", "ניאותין", "בהן:", "אמר", "רבא", "חכמים", "ותלמידיהם", "מותרין", "דאמר", "ריב\"ל", "מאי", "בי", "רבנן", "ביתא", "דרבנן:"]
def paragraph7 : List String := ["ואין", "נכנסין", "בהן", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים:", "כי", "הא", "דרבינא", "ורב", "אדא", "בר", "מתנה", "הוו", "קיימי", "ושאלי", "שאילתא", "מרבא", "אתא", "זילחא", "דמיטרא", "עיילי", "לבי", "כנישתא", "אמרי", "האי", "דעיילינן", "לבי", "כנישתא", "לאו", "משום", "מיטרא", "אלא", "משום", "דשמעתא", "בעא", "צילותא", "כיומא", "דאסתנא"]

def words : List String := paragraph6 ++ paragraph7
abbrev entryProper (forStudy : Bool) := forStudy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 28).take 3 = ["אדא", "בר", "מתנה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((paragraph7.drop 11).take 1 = ["דרבינא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 47).take 8 = ["לאו", "משום", "מיטרא", "אלא", "משום", "דשמעתא", "בעא", "צילותא"]) ∧
    (entryProper s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u : Bool) :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 5).take 3 = ["חכמים", "ותלמידיהם", "מותרין"]) ∧
    (entryProper true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ShelterInTheSynagogue
