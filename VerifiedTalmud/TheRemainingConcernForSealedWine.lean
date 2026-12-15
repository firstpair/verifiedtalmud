import VerifiedTalmud.Catalog
/-! 69b:11. Set aside a newly bored hole and forgery of the seal in accordance with the two named opinions. Compare two barrels differing only in the concern about the existing vent identified by the answer. -/
namespace Talmud.TheRemainingConcernForSealedWine
open Catalog

def words : List String := ["וכי", "מאחר", "דקיימא", "לן", "כוותיה", "דרשב\"ג", "דלא", "חייש", "לשתומא", "והלכתא", "כוותיה", "דרבי", "אליעזר", "דלא", "חייש", "לזיופא", "האידנא", "מאי", "טעמא", "לא", "מותבינן", "חמרא", "ביד", "עובדי", "כוכבים", "משום", "שייכא"]

abbrev concern (newHole forgedSeal vent : Bool) := newHole || forgedSeal || vent

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 5).take 1 = ["דרשב\"ג"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 5 = ["כוותיה", "דרשב\"ג", "דלא", "חייש", "לשתומא"] ∧
     (words.drop 10).take 6 = ["כוותיה", "דרבי", "אליעזר", "דלא", "חייש", "לזיופא"]) ∧
    (concern false false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 10 = ["מאי", "טעמא", "לא", "מותבינן", "חמרא", "ביד", "עובדי", "כוכבים", "משום", "שייכא"]) ∧
    (concern false false false = false ∧ concern false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRemainingConcernForSealedWine
