import VerifiedTalmud.Catalog
/-! 42b:17. The attribution to Rabban Gamliel is qualified by the boat case before the request for a reason. Only the two-word question follows the agreed ruling in this paragraph. The answer belongs to the continuation. -/
namespace Talmud.TheBoatAndTheUnansweredWhy
open Catalog

def words : List String := ["דכולי", "עלמא", "מיהת", "הלכה", "כרבן", "גמליאל", "בספינה", "מאי", "טעמא"]

abbrev scopeWords := words.take 7

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 4).take 2 = ["כרבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 7 = ["דכולי", "עלמא", "מיהת", "הלכה", "כרבן", "גמליאל", "בספינה"]) ∧
    (scopeWords.getLast? = some "בספינה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 7).take 2 = ["מאי", "טעמא"]) ∧
    (words.drop 7 = ["מאי","טעמא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBoatAndTheUnansweredWhy
