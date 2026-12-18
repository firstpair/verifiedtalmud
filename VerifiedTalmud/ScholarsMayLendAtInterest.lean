import VerifiedTalmud.Catalog
/-! 71a:2. The flag says whether the lender is a scholar. He will not learn from the gentile’s ways. -/
namespace Talmud.ScholarsMayLendAtInterest
open Catalog

def words : List String := ["רבינא", "אמר", "הכא", "בתלמידי", "חכמים", "עסקינן", "טעמא", "מאי", "גזור", "רבנן", "שמא", "ילמוד", "ממעשיו", "וכיון", "דתלמיד", "חכם", "הוא", "לא", "ילמוד", "ממעשיו"]

abbrev permitted2619 (scholar : Bool) : Bool := scholar

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 4 = ["הכא", "בתלמידי", "חכמים", "עסקינן"]) ∧
    (permitted2619 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 7 = ["וכיון", "דתלמיד", "חכם", "הוא", "לא", "ילמוד", "ממעשיו"]) ∧
    (permitted2619 true = true ∧ permitted2619 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScholarsMayLendAtInterest
