import VerifiedTalmud.Catalog
/-! 118a:1. Model equal allotments per entrant. The word לרב refers to the larger group in the verse. For any positive unit, adding a recipient strictly increases the family total. The text leaves the need for the verse unresolved. -/
namespace Talmud.MoreEntrantsAndMoreInheritance
open Catalog

def words : List String := ["אלא", "למאן", "דאמר", "לבאי", "הארץ", "מאי", "לרב", "תרבו", "נחלתו", "קשיא"]

abbrev land (unit count : Nat) := unit * count

theorem textualCase (u n : Nat) :
    ((words.drop 1).take 4 = ["למאן", "דאמר", "לבאי", "הארץ"] ∧
     (words.drop 6).take 3 = ["לרב", "תרבו", "נחלתו"]) ∧
    (land u (n+1) = land u n + u) := by
  refine ⟨by decide, ?_⟩
  exact Nat.mul_succ u n

theorem consequence (u n : Nat) :
    ((words.drop 5).take 5 = ["מאי", "לרב", "תרבו", "נחלתו", "קשיא"]) ∧
    (0 < u → land u n < land u (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold land; rw [Nat.mul_succ]; omega

end Talmud.MoreEntrantsAndMoreInheritance
