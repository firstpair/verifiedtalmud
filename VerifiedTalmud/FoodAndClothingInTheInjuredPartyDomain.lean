import VerifiedTalmud.Catalog
/-! 19b:12. Use an even loss in the injured party’s domain. Represent the ordinary forewarned case by full payment and clothing by half. Compare ordinary eating only with zero public-domain damages. Exclude any separate compensation for benefit. -/
namespace Talmud.FoodAndClothingInTheInjuredPartyDomain
open Catalog

def words : List String := ["מתני׳", "כיצד", "השן", "מועדת", "לאכול", "את", "הראוי", "לה", "הבהמה", "מועדת", "לאכול", "פירות", "וירקות", "אכלה", "כסות", "או", "כלים", "משלם", "חצי", "נזק", "במה", "דברים", "אמורים", "ברשות", "הניזק", "אבל", "ברשות", "הרבים", "פטור"]

abbrev damageDue (ordinary : Bool) (half : Nat) := if ordinary then half + half else half

theorem textualCase (h : Nat) :
    ((words.drop 8).take 5 = ["הבהמה", "מועדת", "לאכול", "פירות", "וירקות"] ∧
     (words.drop 13).take 7 = ["אכלה", "כסות", "או", "כלים", "משלם", "חצי", "נזק"]) ∧
    (damageDue true h = 2 * damageDue false h) := by
  refine ⟨by decide, ?_⟩
  simp [damageDue]; omega

theorem consequence (h : Nat) :
    ((words.drop 20).take 9 = ["במה", "דברים", "אמורים", "ברשות", "הניזק", "אבל", "ברשות", "הרבים", "פטור"]) ∧
    (0 < damageDue true h ↔ 0 < h) := by
  refine ⟨by decide, ?_⟩
  simp [damageDue] <;> omega

end Talmud.FoodAndClothingInTheInjuredPartyDomain
