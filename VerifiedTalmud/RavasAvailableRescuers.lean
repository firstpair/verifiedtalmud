import VerifiedTalmud.Catalog
/-! 93b:14. Assume nearby officials respond reliably and isolate rescue by this route. Model both presence and absence of responders. Without responders this channel cannot distinguish the two actions. -/
namespace Talmud.RavasAvailableRescuers
open Catalog

def words : List String := ["אמר", "רבא", "התם", "גברי", "דפרמוסקא", "הוו", "קיימי", "דאי", "רמא", "קלא", "הוו", "אתו", "ומצלין", "ליה:"]

abbrev rescue (present call : Bool) := present && call
abbrev missed (present call : Bool) := rescue present true = true ∧ rescue present call = false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["גברי", "דפרמוסקא", "הוו", "קיימי"] ∧
     (words.drop 7).take 7 = ["דאי", "רמא", "קלא", "הוו", "אתו", "ומצלין", "ליה:"]) ∧
    (missed p c ↔ p = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["דאי", "רמא", "קלא", "הוו", "אתו", "ומצלין", "ליה:"]) ∧
    (rescue p true = rescue p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavasAvailableRescuers
