import VerifiedTalmud.Catalog
/-! 29a:5–6. Fix the reported later departure and leave his initial status open at this point of the argument. Test a proposed guarantee based on completed years of service alone. -/
namespace Talmud.EightyYearsAndTheQuestionOfOrigins
open Catalog

def paragraph5 : List String := ["ולא", "והכתיב", "(יחזקאל", "יח,", "כד)", "ובשוב", "צדיק", "מצדקתו", "ועשה", "עול", "ההוא", "רשע", "מעיקרו", "אבל", "צדיק", "מעיקרו", "לא"]
def paragraph6 : List String := ["ולא", "והא", "תנן", "אל", "תאמין", "בעצמך", "עד", "יום", "מותך", "שהרי", "יוחנן", "כ\"ג", "שמש", "בכהונה", "גדולה", "שמנים", "שנה", "ולבסוף", "נעשה", "צדוקי"]

def words : List String := paragraph5 ++ paragraph6
abbrev counterexample (initiallyRighteous laterDeparture : Bool) := initiallyRighteous && laterDeparture
abbrev years := 80

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 2).take 1 = ["(יחזקאל"]) else
  if p = «yochanan-the-high-priest» then decide ((words.drop 27).take 1 = ["יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 10).take 7 = ["ההוא", "רשע", "מעיקרו", "אבל", "צדיק", "מעיקרו", "לא"] ∧
     (words.drop 26).take 3 = ["שהרי", "יוחנן", "כ\"ג"]) ∧
    (counterexample i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (minimum : Nat) :
    (inPassage «ezekiel» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 29).take 8 = ["שמש", "בכהונה", "גדולה", "שמנים", "שנה", "ולבסוף", "נעשה", "צדוקי"]) ∧
    ((∃ extra : Nat, years = minimum + extra) ↔ minimum ≤ 80) := by
  refine ⟨by decide, ?_⟩
  unfold years
  constructor
  · rintro ⟨e, h⟩
    omega
  · intro h
    exact ⟨80 - minimum, by omega⟩

end Talmud.EightyYearsAndTheQuestionOfOrigins
