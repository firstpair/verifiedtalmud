import VerifiedTalmud.Catalog
/-! 20a:9–10. The flag says whether it covets. Women, slaves and minors exempt. -/
namespace Talmud.EyeNotFeedingOnOthers
open Catalog

def paragraph9 : List String := ["ואב\"א", "עין", "שלא", "רצתה", "לזון", "ממה", "שאינו", "שלו", "אין", "עין", "הרע", "שולטת", "בו:"]
def paragraph10 : List String := ["מתני׳", "נשים", "ועבדים", "וקטנים", "פטורין", "מק\"ש"]

def words : List String := paragraph9 ++ paragraph10
abbrev evilEye3770 (covets : Bool) : Bool := covets

theorem textualCase  :
    ((words.drop 1).take 7 = ["עין", "שלא", "רצתה", "לזון", "ממה", "שאינו", "שלו"]) ∧
    (evilEye3770 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["נשים", "ועבדים", "וקטנים", "פטורין", "מק\"ש"]) ∧
    (evilEye3770 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EyeNotFeedingOnOthers
