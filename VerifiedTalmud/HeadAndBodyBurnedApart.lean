import VerifiedTalmud.Catalog
/-! 65a:12–13. Act 0 is the pinching of a sin offering, 1 the pinching of a burnt offering, 2 its burning. Pinching is juxtaposed to burning, which treats the head and body separately; the sin offering is pinched without severing. “And he shall burn it” covers the body, so the earlier “and burn it on the altar” speaks of burning the head by itself. -/
namespace Talmud.HeadAndBodyBurnedApart
open Catalog

def paragraph12 : List String := ["אי", "מה", "להלן", "מולק", "ואינו", "מבדיל", "אף", "כאן", "מולק", "ואינו", "מבדיל", "ת\"ל", "ומלק", "והקטיר", "מה", "הקטרה", "הראש", "לעצמו", "והגוף", "לעצמו", "אף", "מליקה", "הראש", "לעצמו", "והגוף", "לעצמו"]
def paragraph13 : List String := ["ומנין", "שהקטרת", "הראש", "בעצמו", "והגוף", "בעצמו", "שנאמר", "(ויקרא", "א,", "יז)", "והקטיר", "אותו", "הרי", "הקטרת", "הגוף", "אמורה", "הא", "מה", "אני", "מקיים", "(ויקרא", "א,", "טו)", "והקטיר", "המזבחה", "בהקטרת", "הראש", "הכתוב", "מדבר"]

def words : List String := paragraph12 ++ paragraph13
abbrev separates (act : Nat) : Bool := act == 1 || act == 2

theorem textualCase  :
    ((words.drop 12).take 8 = ["ומלק", "והקטיר", "מה", "הקטרה", "הראש", "לעצמו", "והגוף", "לעצמו"]) ∧
    (separates 1 = true ∧ separates 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 4 = ["בהקטרת", "הראש", "הכתוב", "מדבר"]) ∧
    (separates 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadAndBodyBurnedApart
