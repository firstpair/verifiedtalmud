import VerifiedTalmud.Catalog
/-! 7b:1–2. Use a rectangular footprint with each side measured in handbreadths. Hold the other conditions for this domain fixed. Index vertical layers from zero. The first ten layers run from zero through nine. -/
namespace Talmud.TwoDimensionalLimitsOfTheKarmelit
open Catalog

def paragraph1 : List String := ["אלא", "דאין", "רה\"ר", "למעלה", "מי'", "מתני'", "היא", "דתנן", "הזורק", "ד'", "אמות", "בכותל", "למעלה", "מי'", "טפחים", "כזורק", "באויר", "למטה", "מי'", "טפחים", "כזורק", "בארץ"]
def paragraph2 : List String := ["אלא", "אכרמלית", "דאין", "כרמלית", "למעלה", "מי'", "ואקילו", "בה", "רבנן", "מקולי", "רה\"י", "ומקולי", "רה\"ר", "מקולי", "רה\"י", "דאי", "איכא", "מקום", "ארבעה", "הוא", "דהויא", "כרמלית", "ואי", "לא", "מקום", "פטור", "בעלמא", "הוא", "מקולי", "רה\"ר", "דעד", "י'", "טפחים", "הוא", "דהויא", "כרמלי'", "למעלה", "מי'", "טפחים", "לא", "הויא", "כרמלי':"]

def words : List String := paragraph1 ++ paragraph2
abbrev footprint (w d : Nat) := 4 ≤ w ∧ 4 ≤ d
abbrev within (w d h : Nat) := footprint w d ∧ h < 10

theorem textualCase (w d : Nat) :
    ((words.drop 22).take 2 = ["אלא", "אכרמלית"] ∧
     (words.drop 37).take 13 = ["דאי", "איכא", "מקום", "ארבעה", "הוא", "דהויא", "כרמלית", "ואי", "לא", "מקום", "פטור", "בעלמא", "הוא"]) ∧
    (w < 4 → ¬ footprint w d) := by
  refine ⟨by decide, ?_⟩
  unfold footprint
  omega

theorem consequence (w d h : Nat) :
    ((words.drop 50).take 8 = ["מקולי", "רה\"ר", "דעד", "י'", "טפחים", "הוא", "דהויא", "כרמלי'"] ∧
     (words.drop 58).take 6 = ["למעלה", "מי'", "טפחים", "לא", "הויא", "כרמלי':"]) ∧
    (¬ within w d h ↔ w < 4 ∨ d < 4 ∨ 10 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold within footprint
  omega

end Talmud.TwoDimensionalLimitsOfTheKarmelit
