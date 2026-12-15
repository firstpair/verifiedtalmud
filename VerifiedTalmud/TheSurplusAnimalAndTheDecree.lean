import VerifiedTalmud.Catalog
/-! 12a:15. Consider using the animal itself as a supplementary burnt offering. Assume the underlying prohibition before atonement. In the proposed comparison the only additional barrier is the decree against confusing the two stages. -/
namespace Talmud.TheSurplusAnimalAndTheDecree
open Catalog

def words : List String := ["וליקרב", "הא", "גופא", "עולה", "אלא", "לאו", "גזירה", "לאחר", "כפרה", "אטו", "לפני", "כפרה", "שמע", "מינה"]

abbrev direct (atoned decree : Bool) := atoned && !decree

theorem textualCase (d : Bool) :
    ((words.drop 0).take 4 = ["וליקרב", "הא", "גופא", "עולה"]) ∧
    (direct false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 6).take 8 = ["גזירה", "לאחר", "כפרה", "אטו", "לפני", "כפרה", "שמע", "מינה"]) ∧
    (direct true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheSurplusAnimalAndTheDecree
