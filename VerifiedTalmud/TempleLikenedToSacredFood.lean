import VerifiedTalmud.Catalog
/-! 7a:6–7. Items coded 1 sacred food, 2 the Temple, 3 teruma; the verse juxtaposes the Temple to sacred items. “Any sacred item” includes teruma in the ban on touching, yet teruma eaten impure brings no sliding-scale offering. -/
namespace Talmud.TempleLikenedToSacredFood
open Catalog

def paragraph6 : List String := ["אשכחן", "טומאת", "קודש", "טומאת", "מקדש", "מנלן", "אמר", "קרא", "(ויקרא", "יב,", "ד)", "בכל", "קדש", "לא", "תגע", "ואל", "המקדש", "לא", "תבא", "איתקש", "מקדש", "לקודש"]
def paragraph7 : List String := ["אי", "הכי", "תרומה", "נמי", "דאמר", "מר", "בכל", "קדש", "לא", "תגע", "לרבות", "את", "התרומה"]

def words : List String := paragraph6 ++ paragraph7
abbrev slidingScale (k : Nat) : Bool := k == 1 || k == 2
abbrev touchBanCovers (k : Nat) : Bool := decide (k ≤ 3)

theorem textualCase  :
    ((words.drop 19).take 3 = ["איתקש", "מקדש", "לקודש"]) ∧
    (slidingScale 2 = slidingScale 1 ∧ slidingScale 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["בכל", "קדש", "לא", "תגע", "לרבות", "את", "התרומה"]) ∧
    (touchBanCovers 3 = true ∧ slidingScale 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleLikenedToSacredFood
