import VerifiedTalmud.Catalog
/-! 66a:1–2. The flag says whether he acts by an omen. Weasels, birds and fish. -/
namespace Talmud.DivinationByWeaselsAndBirds
open Catalog

def paragraph1 : List String := ["אל", "תתחיל", "בי", "שחרית", "הוא", "ראש", "חודש", "הוא", "מוצאי", "שבת", "הוא"]
def paragraph2 : List String := ["תנו", "רבנן", "(ויקרא", "יט,", "כו)", "לא", "תנחשו", "ולא", "תעוננו", "כגון", "אלו", "המנחשים", "בחולדה", "בעופות", "ובדגים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev divination3156 (omen : Bool) : Bool := omen

theorem textualCase  :
    ((words.drop 0).take 5 = ["אל", "תתחיל", "בי", "שחרית", "הוא"]) ∧
    (divination3156 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["כגון", "אלו", "המנחשים", "בחולדה", "בעופות", "ובדגים:"]) ∧
    (divination3156 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivinationByWeaselsAndBirds
