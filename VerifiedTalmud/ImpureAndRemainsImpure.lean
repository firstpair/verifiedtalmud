import VerifiedTalmud.Catalog
/-! 42b:8. The flag says whether he is already impure. He is already impure. -/
namespace Talmud.ImpureAndRemainsImpure
open Catalog

def words : List String := ["אבל", "טומאה", "וטומאה", "לא", "דהא", "מיטמא", "וקאים"]

abbrev liableAgain3098 (alreadyImpure : Bool) : Bool := !alreadyImpure

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "טומאה", "וטומאה", "לא"]) ∧
    (liableAgain3098 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["דהא", "מיטמא", "וקאים"]) ∧
    (liableAgain3098 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureAndRemainsImpure
