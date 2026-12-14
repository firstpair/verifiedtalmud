import VerifiedTalmud.Catalog
/-! 22a:7–9. Even the primary relations are forbidden to converts only so that people not say they came to a lesser sanctity, so no decree was added. Rav Naḥman allows it from the outset only for paternal brothers. Ameimar allows both. -/
namespace Talmud.ConvertBrothersTestify
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "חזי", "מר", "האי", "מרבנן", "דאתא", "ממערבא", "ואמר", "בעו", "במערבא", "גזרו", "שניות", "בגרים", "או", "לא", "גזרו", "שניות", "בגרים"]
def paragraph8 : List String := ["אמר", "ליה", "השתא", "ומה", "ערוה", "גופה", "אי", "לאו", "שלא", "יאמרו", "באין", "מקדושה", "חמורה", "לקדושה", "קלה", "לא", "גזרו", "בהו", "רבנן", "שניות", "מיבעיא"]
def paragraph9 : List String := ["אמר", "רב", "נחמן", "גרים", "הואיל", "ואתו", "לידן", "נימא", "בהו", "מלתא", "אחין", "מן", "האם", "לא", "יעידו", "ואם", "העידו", "עדותן", "עדות", "אחין", "מן", "האב", "מעידין", "לכתחלה", "אמימר", "אמר", "אפילו", "אחין", "מן", "האם", "נמי", "מעידין", "לכתחלה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev secondaryDecreed (primaryBiblical : Bool) := primaryBiblical
abbrev upFront (paternal amemarView : Bool) := paternal || amemarView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["לרב", "נחמן"]) else
  if p = «amemar» then decide ((words.drop 67).take 1 = ["אמימר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 37).take 6 = ["לא", "גזרו", "בהו", "רבנן", "שניות", "מיבעיא"]) ∧
    (secondaryDecreed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 69).take 7 = ["אפילו", "אחין", "מן", "האם", "נמי", "מעידין", "לכתחלה"]) ∧
    (upFront false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ConvertBrothersTestify
