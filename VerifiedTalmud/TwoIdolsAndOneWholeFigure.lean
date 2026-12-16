import VerifiedTalmud.Catalog
/-! 29a:1. Continue Rava’s account on 28b. The first four words attribute an intention to the addressee, then the remaining three describe the offered hand. The previous page counts two figures initially. The damage underlying the inscription leaves exactly one intact if exactly one was broken. -/
namespace Talmud.TwoIdolsAndOneWholeFigure
open Catalog

def words : List String := ["אנת", "צבית", "לחרובי", "ביתא", "ידך", "אשלימת", "ליה"]

abbrev whole301 (initial broken : Nat) := initial - broken
abbrev request301 := words.take 4

theorem textualCase  :
    ((words.drop 0).take 4 = ["אנת", "צבית", "לחרובי", "ביתא"] ∧
     (words.drop 4).take 3 = ["ידך", "אשלימת", "ליה"]) ∧
    (request301 = ["אנת","צבית","לחרובי","ביתא"] ∧ words.drop 4 = ["ידך","אשלימת","ליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Nat) :
    ((words.drop 4).take 3 = ["ידך", "אשלימת", "ליה"]) ∧
    (whole301 2 b = 1 ↔ b = 1) := by
  refine ⟨by decide, ?_⟩
  unfold whole301
  omega

end Talmud.TwoIdolsAndOneWholeFigure
