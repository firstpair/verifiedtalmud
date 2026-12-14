import VerifiedTalmud.Catalog
/-! 73b:1–2. The number is the categories performed, the flag marks the count taught. The count makes him liable for each of the thirty-nine in one lapse; without it one offering might seem enough. Code 1 is sowing first, code 2 plowing first; the flags mark Eretz Yisrael and a practice of plowing first. The tanna was in Eretz Yisrael, where they sow first. -/
namespace Talmud.WhyTheLaborsAreCounted
open Catalog

def paragraph1 : List String := ["גמ׳", "מנינא", "למה", "לי", "א\"ר", "יוחנן", "שאם", "עשאן", "כולם", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת:"]
def paragraph2 : List String := ["הזורע", "והחורש:", "מכדי", "מכרב", "כרבי", "ברישא", "ליתני", "חורש", "והדר", "ליתני", "זורע", "תנא", "בארץ", "ישראל", "קאי", "דזרעי", "ברישא", "והדר", "כרבי"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableOfferings (categories : Nat) (countTaught : Bool) : Nat := if countTaught then categories else 1
abbrev firstLabor (eretzYisrael : Bool) (plowFirst : Bool) : Nat := if eretzYisrael then 1 else if plowFirst then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 9 = ["שאם", "עשאן", "כולם", "בהעלם", "אחד", "חייב", "על", "כל", "אחת"]) ∧
    (liableOfferings 39 true = 39 ∧ liableOfferings 39 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 8 = ["תנא", "בארץ", "ישראל", "קאי", "דזרעי", "ברישא", "והדר", "כרבי"]) ∧
    (firstLabor true p = 1 ∧ firstLabor false true = 2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhyTheLaborsAreCounted
