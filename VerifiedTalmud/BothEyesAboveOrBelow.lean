import VerifiedTalmud.Catalog
/-! 44a:1–2. The flag says whether the eyes are aligned. The Gemara asks. -/
namespace Talmud.BothEyesAboveOrBelow
open Catalog

def paragraph1 : List String := ["אע\"פ", "שאינו", "כוחל", "שתי", "עיניו", "כאחת:"]
def paragraph2 : List String := ["שתי", "עיניו", "למטה:", "מה", "שתי", "עיניו", "למעלה", "שתי", "עיניו", "למטה", "אילימא", "שתי", "עיניו", "למעלה", "דחזי", "למעלה", "שתי", "עיניו", "למטה", "דחזי", "למטה", "עינו", "אחת", "למעלה", "ועינו", "אחת", "למטה", "דחזאי", "עינו", "אחת", "למטה", "ועינו", "אחת", "למעלה", "היינו", "רואה", "את", "החדר", "ואת", "העלייה", "כאחת"]

def words : List String := paragraph1 ++ paragraph2
abbrev blemish3157 (eyesAligned : Bool) : Bool := !eyesAligned

theorem textualCase  :
    ((words.drop 0).take 6 = ["אע\"פ", "שאינו", "כוחל", "שתי", "עיניו", "כאחת:"]) ∧
    (blemish3157 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 10 = ["שתי", "עיניו", "למטה:", "מה", "שתי", "עיניו", "למעלה", "שתי", "עיניו", "למטה"]) ∧
    (blemish3157 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothEyesAboveOrBelow
