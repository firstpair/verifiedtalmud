import VerifiedTalmud.Catalog
/-! 5a:17–18. A single qualifying injury to tooth or eye suffices for the servant’s release. Use one as the reference extent. Model only the order of the analogy to atonement. Assuming the inference is monotone in extent, a larger scope preserves the premise. -/
namespace Talmud.TheSingleLimbAndTheWholeBody
open Catalog

def paragraph17 : List String := ["אלא", "מה", "ת\"ל", "(תהלים", "צד,", "יב)", "ומתורתך", "תלמדנו", "אל", "תקרי", "תלמדנו", "אלא", "תלמדנו", "דבר", "זה", "מתורתך", "תלמדנו"]
def paragraph18 : List String := ["ק\"ו", "משן", "ועין", "מה", "שן", "ועין", "שהן", "אחד", "מאבריו", "של", "אדם", "עבד", "יוצא", "בהן", "לחרות", "יסורין", "שממרקין", "כל", "גופו", "של", "אדם", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph17 ++ paragraph18
abbrev release144 (extent : Nat) := 1 ≤ extent

theorem textualCase  :
    ((words.drop 6).take 2 = ["ומתורתך", "תלמדנו"] ∧
     (words.drop 17).take 3 = ["ק\"ו", "משן", "ועין"] ∧
     (words.drop 28).take 4 = ["עבד", "יוצא", "בהן", "לחרות"]) ∧
    (release144 1 ∧ ¬ release144 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (part whole : Nat) :
    ((words.drop 32).take 6 = ["יסורין", "שממרקין", "כל", "גופו", "של", "אדם"] ∧
     (words.drop 38).take 4 = ["על", "אחת", "כמה", "וכמה"]) ∧
    (release144 part → part < whole → release144 whole) := by
  refine ⟨by decide, ?_⟩
  unfold release144; omega

end Talmud.TheSingleLimbAndTheWholeBody
