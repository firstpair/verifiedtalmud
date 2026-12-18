import VerifiedTalmud.Catalog
/-! 116a:1–2. A compromise; the flag says whether a third opinion decides. A third view does not decide. -/
namespace Talmud.NoThirdDecidingView
open Catalog

def paragraph1 : List String := ["תשפך", "הכל", "וב\"ה", "אומרים", "תעשה", "זילוף", "אמר", "ר'", "ישמעאל", "ב\"ר", "יוסי", "אני", "אכריע", "בבית", "תעשה", "זילוף", "ובשדה", "תשפך", "הכל"]
def paragraph2 : List String := ["איכא", "דאמרי", "בישן", "תעשה", "זילוף", "ובחדש", "תשפך", "הכל", "אמרו", "לו", "אין", "הכרעה", "שלישית", "מכרעת:"]

def words : List String := paragraph1 ++ paragraph2
abbrev accepted3169 (third : Bool) : Bool := !third

theorem textualCase  :
    ((words.drop 6).take 7 = ["אמר", "ר'", "ישמעאל", "ב\"ר", "יוסי", "אני", "אכריע"]) ∧
    (accepted3169 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 6 = ["אמרו", "לו", "אין", "הכרעה", "שלישית", "מכרעת:"]) ∧
    (accepted3169 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoThirdDecidingView
