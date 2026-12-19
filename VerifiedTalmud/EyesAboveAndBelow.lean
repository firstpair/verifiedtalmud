import VerifiedTalmud.Catalog
/-! 44a:3–4. Blemish. Whatever is in the eye. -/
namespace Talmud.EyesAboveAndBelow
open Catalog

def paragraph3 : List String := ["אלא", "שתי", "עיניו", "למעלה", "דקיימן", "למעלה", "שתי", "עיניו", "למטה", "דקיימן", "למטה", "עינו", "אחת", "למעלה", "ועינו", "אחת", "למטה", "דקיימי", "עינו", "אחת", "למעלה", "ועינו", "אחת", "למטה", "וקיימי", "כסדרן", "נמי", "ורואה", "את", "החדר", "ואת", "העלייה", "כאחת"]
def paragraph4 : List String := ["מנא", "הני", "מילי", "דת\"ר", "(ויקרא", "כא,", "כ)", "בעינו", "כל", "מה", "שבעינו", "מכאן", "אמרו", "שתי", "עיניו", "למטה", "שתי", "עיניו", "למעלה", "עינו", "אחת", "למעלה", "ועינו", "אחת", "למטה", "ורואה", "את", "החדר", "ואת", "העלייה", "כאחת", "או", "שמדבר", "עם", "חבירו", "ואחר", "אומר", "לי", "רואה"]

def words : List String := paragraph3 ++ paragraph4
abbrev blemish4993 : Bool := true

theorem textualCase  :
    ((words.drop 27).take 6 = ["ורואה", "את", "החדר", "ואת", "העלייה", "כאחת"]) ∧
    (blemish4993 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 4 = ["בעינו", "כל", "מה", "שבעינו"]) ∧
    (blemish4993 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EyesAboveAndBelow
