import VerifiedTalmud.Catalog
/-! 33b:1. The flag says whether he reached it. Different. -/
namespace Talmud.MinorReachedEducation
open Catalog

def words : List String := ["בקטן", "שהגיע", "לחינוך", "כאן", "בקטן", "שלא", "הגיע", "לחינוך:"]

abbrev educated4349 (reached : Bool) : Bool := reached

theorem textualCase  :
    ((words.drop 0).take 3 = ["בקטן", "שהגיע", "לחינוך"]) ∧
    (educated4349 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["כאן", "בקטן", "שלא", "הגיע", "לחינוך:"]) ∧
    (educated4349 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorReachedEducation
