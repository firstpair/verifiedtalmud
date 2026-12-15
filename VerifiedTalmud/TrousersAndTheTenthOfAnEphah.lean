import VerifiedTalmud.Catalog
/-! 5b:4–5. The flags mark that the item is written in the portion and that it is included by “and this is the thing”. Rabbi Yosei bar Ḥanina includes the trousers and the tenth of an ephah, which are not written there, by the second. The flags mark the word “this” in the inauguration and in “this is the offering of Aaron and his sons”. The verbal analogy needs both. -/
namespace Talmud.TrousersAndTheTenthOfAnEphah
open Catalog

def paragraph4 : List String := ["א\"ר", "יוסי", "בר", "חנינא", "מכנסים", "אין", "כתובין", "בפרשה", "כשהוא", "אומר", "(שמות", "כט,", "א)", "וזה", "הדבר", "אשר", "תעשה", "להם", "לקדש", "אותם", "לכהן", "להביא", "המכנסים", "ועשירית", "האיפה"]
def paragraph5 : List String := ["בשלמא", "מכנסים", "כתיבי", "בענינא", "דבגדים", "אלא", "עשירית", "האיפה", "מנא", "לן", "אתיא", "זה", "זה", "(ויקרא", "ו,", "יג)", "מוזה", "קרבן", "אהרן", "ובניו", "אשר", "יקריבו", "לה'", "עשירית", "האיפה"]

def words : List String := paragraph4 ++ paragraph5
abbrev includedInInauguration (inPortion includedByThisThing : Bool) : Bool := inPortion || includedByThisThing
abbrev derivedByAnalogy (zehHere zehThere : Bool) : Bool := zehHere && zehThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 4 = ["מכנסים", "אין", "כתובין", "בפרשה"]) ∧
    (includedInInauguration p t = true ↔ p = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (h t : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 35).take 3 = ["אתיא", "זה", "זה"]) ∧
    (derivedByAnalogy h t = true ↔ h = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.TrousersAndTheTenthOfAnEphah
