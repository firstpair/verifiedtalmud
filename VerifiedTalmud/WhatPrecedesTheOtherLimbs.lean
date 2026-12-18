import VerifiedTalmud.Catalog
/-! 25b:15–16. The passage explains the pairing by the abundance of bone in the head. Model the paired ascent by equal ranks and precedence by strict inequality. Isolate only the quoted precedence requirement and the pairing. Two schedules witness that these constraints alone leave the internal order open. -/
namespace Talmud.WhatPrecedesTheOtherLimbs
open Catalog

def paragraph15 : List String := ["מ\"ט", "סלקא", "רגל", "בהדי", "רישא", "משום", "דרישא", "נפישי", "ביה", "עצמות", "קרבא", "רגל", "בהדיה"]
def paragraph16 : List String := ["דכולי", "עלמא", "מיהת", "ראש", "קרב", "ברישא", "מנא", "לן", "דתניא", "מניין", "לראש", "ופדר", "שקודמין", "לכל", "האברים", "ת\"ל", "(ויקרא", "א,", "יב)", "את", "ראשו", "ואת", "פדרו", "וערך", "ואידך", "פדר", "אחרינא"]

def words : List String := paragraph15 ++ paragraph16
abbrev order1354 (head leg fat later : Nat) := head = leg ∧ head < later ∧ fat < later

theorem textualCase (h l f x : Nat) :
    ((words.drop 5).take 8 = ["משום", "דרישא", "נפישי", "ביה", "עצמות", "קרבא", "רגל", "בהדיה"]) ∧
    (order1354 h l f x → l < x) := by
  refine ⟨by decide, ?_⟩
  unfold order1354
  omega

theorem consequence  :
    ((words.drop 22).take 6 = ["מניין", "לראש", "ופדר", "שקודמין", "לכל", "האברים"]) ∧
    (order1354 0 0 1 2 ∧ order1354 1 1 0 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatPrecedesTheOtherLimbs
