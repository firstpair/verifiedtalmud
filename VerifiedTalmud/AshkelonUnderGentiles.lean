import VerifiedTalmud.Catalog
/-! 26b:9. The flag says whether the place is Ashkelon. Gentiles rule there. -/
namespace Talmud.AshkelonUnderGentiles
open Catalog

def words : List String := ["והא", "אשקלון", "דיד", "עובדי", "כוכבים", "תקיפה", "על", "עצמן", "וקתני"]

abbrev gentileRule2752 (ashkelon : Bool) : Bool := ashkelon

theorem textualCase  :
    ((words.drop 0).take 2 = ["והא", "אשקלון"]) ∧
    (gentileRule2752 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["דיד", "עובדי", "כוכבים", "תקיפה", "על", "עצמן"]) ∧
    (gentileRule2752 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshkelonUnderGentiles
