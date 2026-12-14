import VerifiedTalmud.Catalog
/-! 72a:11–13. The first flag records that the theft was complete when he lifted it, before he carried it out and violated Shabbat; the second that the purse still exists. Dragging completes the theft and the capital violation at once. The answer reads the exemption as applying only once he threw the purse into a river, so a purse that still exists must be returned. -/
namespace Talmud.PurseStolenOnShabbat
open Catalog

def paragraph11 : List String := ["מתיב", "רב", "ביבי", "בר", "אביי", "הגונב", "כיס", "בשבת", "חייב", "שהרי", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "שבת"]
def paragraph12 : List String := ["היה", "מגרר", "ויוצא", "פטור", "שהרי", "איסור", "גנבה", "ואיסור", "סקילה", "באין", "כאחד"]
def paragraph13 : List String := ["והלכתא", "דשדנהו", "בנהרא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev mustRestore (theftFirst extant : Bool) := theftFirst || extant

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((words.drop 0).take 5 = ["מתיב", "רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 9).take 8 = ["שהרי", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "שבת"]) ∧
    (mustRestore true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 28).take 3 = ["והלכתא", "דשדנהו", "בנהרא"]) ∧
    (mustRestore false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PurseStolenOnShabbat
