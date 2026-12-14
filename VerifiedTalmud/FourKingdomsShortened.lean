import VerifiedTalmud.Catalog
/-! 53b:10. Assume four kingdoms, each lasting as long as four kingdoms actually lasted. Any span below the decreed total is a reduction. The paragraph does not state the shortened length here. -/
namespace Talmud.FourKingdomsShortened
open Catalog

def words : List String := ["מתקיף", "לה", "ר'", "חייא", "בר'", "חיננא", "האי", "לקול", "המולה", "גדולה", "לקול", "מלה", "מיבעיא", "ליה", "אלא", "אמר", "לו", "הקב\"ה", "לאברהם", "קולך", "שמעתי", "וחמלתי", "עליהם", "אני", "אמרתי", "ישתעבדו", "בארבע", "מלכיות", "כל", "אחת", "ואחת", "כשיעור", "ארבע", "מלכיות"]

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 18).take 1 = ["לאברהם"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abraham» = true ∧
     (words.drop 26).take 8 = ["בארבע", "מלכיות", "כל", "אחת", "ואחת", "כשיעור", "ארבע", "מלכיות"]) ∧
    (k = 4 → 4*k = 16) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t s : Nat) :
    (inPassage «abraham» = true ∧
     (words.drop 19).take 4 = ["קולך", "שמעתי", "וחמלתי", "עליהם"]) ∧
    (t = 16 → s < t → s < 16 ∧ 0 < t - s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourKingdomsShortened
