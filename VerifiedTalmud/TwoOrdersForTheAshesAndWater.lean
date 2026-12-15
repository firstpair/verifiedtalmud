import VerifiedTalmud.Catalog
/-! 16b:17–20. Hold the mixing requirement common to both readings. Compare the permissive reading to the Rabbis’ sequence. Treat the ashes as the facilitating material. In the two-step model the last ingredient goes on top. -/
namespace Talmud.TwoOrdersForTheAshesAndWater
open Catalog

def paragraph17 : List String := ["והתם", "מנלן", "תרי", "קראי", "כתיבי", "כתיב", "עליו", "אלמא", "אפר", "ברישא", "וכתיב", "מים", "חיים", "אל", "כלי", "אלמא", "מים", "ברישא", "הא", "כיצד", "רצה", "זה", "נותן", "רצה", "זה", "נותן"]
def paragraph18 : List String := ["ורבנן", "אל", "כלי", "דוקא", "עליו", "לערבן"]
def paragraph19 : List String := ["ואימא", "עליו", "דוקא", "אל", "כלי", "שתהא", "חיותן", "בכלי"]
def paragraph20 : List String := ["מה", "מצינו", "בכל", "מקום", "מכשיר", "למעלה", "אף", "כאן", "מכשיר", "למעלה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev allowed (strict waterFirst mixed : Bool) := mixed && (!strict || waterFirst)

theorem textualCase (w m : Bool) :
    ((words.drop 20).take 6 = ["רצה", "זה", "נותן", "רצה", "זה", "נותן"] ∧
     (words.drop 26).take 6 = ["ורבנן", "אל", "כלי", "דוקא", "עליו", "לערבן"]) ∧
    (allowed false w m ≠ allowed true w m ↔ m = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (w : Bool) :
    ((words.drop 32).take 3 = ["ואימא", "עליו", "דוקא"] ∧
     (words.drop 40).take 10 = ["מה", "מצינו", "בכל", "מקום", "מכשיר", "למעלה", "אף", "כאן", "מכשיר", "למעלה"]) ∧
    (allowed true w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoOrdersForTheAshesAndWater
