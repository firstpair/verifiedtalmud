import VerifiedTalmud.Catalog
/-! 54a:15–16. The flags mark that the foreleg is bound and that the hind leg is bound to it, like Isaac son of Abraham. Akud needs both. The flags mark that the camels are tied together and that he pulls them. With both he looks like someone going to the market fair. -/
namespace Talmud.BoundLikeIsaacAndCamelsTiedTogether
open Catalog

def paragraph15 : List String := ["אלא", "הוא", "דאמר", "כי", "האי", "תנא", "עקוד", "עקידת", "יד", "ורגל", "כיצחק", "בן", "אברהם", "רגול", "שלא", "יכוף", "ידו", "על", "גבי", "זרועו", "ויקשור:"]
def paragraph16 : List String := ["ולא", "יקשור", "גמלים:", "מאי", "טעמא", "אמר", "רב", "אשי", "משום", "דמיחזי", "כמאן", "דאזיל", "לחינגא:"]

def words : List String := paragraph15 ++ paragraph16
abbrev akud (forelegBound hindlegBound : Bool) : Bool := forelegBound && hindlegBound
abbrev looksLikeFair (camelsTied pulled : Bool) : Bool := camelsTied && pulled

def inPassage (p : Person) : Bool :=
  if p = «isaac» then decide ((words.drop 10).take 1 = ["כיצחק"]) else
  if p = «abraham» then decide ((words.drop 12).take 1 = ["אברהם"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["עקוד", "עקידת", "יד", "ורגל"]) ∧
    (akud f h = true ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (t p : Bool) :
    (inPassage «isaac» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["משום", "דמיחזי", "כמאן", "דאזיל"]) ∧
    (looksLikeFair t p = true ↔ t = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.BoundLikeIsaacAndCamelsTiedTogether
