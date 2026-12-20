import VerifiedTalmud.Catalog
import VerifiedTalmud.ForbiddenInAnyQuantity
/-! 72a:1, 72a:2. Model the proposed one-way limitation by using the strict rule only in ordinary cases. A majority of permitted items now separates it from the sacred teaching. Now reserve the stricter rule for sacred objects on grounds of unfitness. In the same range of quantities this would fail to reproduce the ordinary prohibition. -/
namespace Talmud.WhyTeachTwoMixtures
open Catalog

def paragraph1 : List String := ["צריכי", "דאי", "מהתם", "הוה", "אמינא", "להדיוט", "אבל", "לגבוה", "אימא", "לא", "נפסדינהו", "לכולהו"]
def paragraph2 : List String := ["ואי", "מהכא", "הוה", "אמינא", "הני", "מילי", "קדשים", "דמאיס", "אבל", "חולין", "דלא", "מאיס", "אימא", "איסורי", "הנאה", "ליבטלי", "ברובא", "צריכא"]
def context71bp14 : List String := ["דהדיוט", "נמי", "תנא", "ליה", "ואלו", "אסורין", "ואוסרין", "בכל", "שהן", "יין", "נסך", "ועבודת", "כוכבים"]
def words : List String := paragraph1 ++ paragraph2

open ForbiddenInAnyQuantity
def localRule (sacred onlySacred : Bool) (b g : Nat) := forbidden b g (decide (sacred = onlySacred))

theorem ordinaryOnly (b g : Nat) :
    ((context71bp14.drop 4).take 5 = ["ואלו", "אסורין", "ואוסרין", "בכל", "שהן"] ∧
     (words.drop 5).take 7 = ["להדיוט", "אבל", "לגבוה", "אימא", "לא", "נפסדינהו", "לכולהו"]) ∧
    (localRule true false b g ≠ forbidden b g true ↔ 0 < b ∧ b < g) := by
  refine ⟨by decide, ?_⟩
  simp [localRule, forbidden] <;> omega

theorem sacredOnly (b g : Nat) :
    ((words.drop 18).take 2 = ["קדשים", "דמאיס"] ∧
     (words.drop 25).take 4 = ["איסורי", "הנאה", "ליבטלי", "ברובא"]) ∧
    (localRule false true b g ≠ forbidden b g true ↔ 0 < b ∧ b < g) := by
  refine ⟨by decide, ?_⟩
  simp [localRule, forbidden] <;> omega

end Talmud.WhyTeachTwoMixtures
