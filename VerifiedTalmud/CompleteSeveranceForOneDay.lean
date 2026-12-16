import VerifiedTalmud.Catalog
/-! 84a:1. Rava concludes for both opinions that complete severance even for a day dissolves the original bond. No new marriage intervenes. The state tracks only dissolution of the original bond. Once accomplished, repeating the act adds nothing. -/
namespace Talmud.CompleteSeveranceForOneDay
open Catalog

def words : List String := ["מסתברא", "בין", "לרבי", "אליעזר", "בין", "לרבנן", "כיון", "דפסקה", "פסקה:"]

abbrev severed250 (already completeToday : Bool) := already || completeToday

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["בין", "לרבי", "אליעזר", "בין", "לרבנן", "כיון", "דפסקה", "פסקה:"]) ∧
    (severed250 (severed250 false true) d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["כיון", "דפסקה", "פסקה:"]) ∧
    (severed250 (severed250 s true) true = severed250 s true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CompleteSeveranceForOneDay
