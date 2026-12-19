import VerifiedTalmud.Catalog
/-! 67b:5–6. Amorite ways. Amorite ways. -/
namespace Talmud.RoosterCrowingAtNight
open Catalog

def paragraph5 : List String := ["האומר", "שחטו", "תרנגול", "זה", "שקרא", "ערבית", "ותרנגולת", "שקראה", "גברית", "יש", "בו", "משום", "דרכי", "האמורי"]
def paragraph6 : List String := ["אשתה", "ואותיר", "אשתה", "ואותיר", "יש", "בו", "משום", "דרכי", "האמורי"]

def words : List String := paragraph5 ++ paragraph6
abbrev amorite4278 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["שחטו", "תרנגול", "זה", "שקרא", "ערבית"]) ∧
    (amorite4278 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 9 = ["אשתה", "ואותיר", "אשתה", "ואותיר", "יש", "בו", "משום", "דרכי", "האמורי"]) ∧
    (amorite4278 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoosterCrowingAtNight
