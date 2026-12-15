import VerifiedTalmud.Catalog
/-! 11a:2–4. Assume a valid recitation time. Contrast reclining at night with standing by day in a two-posture model. The first flag denotes independent engagement in a mitzva. The second distinguishes the two groom cases in this teaching. -/
namespace Talmud.ShemaPostureAndTheWeddingException
open Catalog

def paragraph2 : List String := ["אמרי", "לך", "ב\"ש", "א\"כ", "נימא", "קרא", "בבקר", "ובערב", "מאי", "בשכבך", "ובקומך", "בשעת", "שכיבה", "שכיבה", "ממש", "ובשעת", "קימה", "קימה", "ממש"]
def paragraph3 : List String := ["וב\"ש", "האי", "ובלכתך", "בדרך", "מאי", "עביד", "להו"]
def paragraph4 : List String := ["ההוא", "מבעי", "להו", "לכדתניא", "בשבתך", "בביתך", "פרט", "לעוסק", "במצוה", "ובלכתך", "בדרך", "פרט", "לחתן", "מכאן", "אמרו", "הכונס", "את", "הבתולה", "פטור", "ואת", "האלמנה", "חייב"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev matchesPosture (night reclining : Bool) := night == reclining
abbrev exemptShema (engaged marryingVirgin : Bool) := engaged || marryingVirgin

theorem textualCase (n p : Bool) :
    ((words.drop 0).take 3 = ["אמרי", "לך", "ב\"ש"] ∧
     (words.drop 11).take 8 = ["בשעת", "שכיבה", "שכיבה", "ממש", "ובשעת", "קימה", "קימה", "ממש"]) ∧
    (matchesPosture n p = false ↔ n ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

theorem consequence (e : Bool) :
    ((words.drop 30).take 5 = ["בשבתך", "בביתך", "פרט", "לעוסק", "במצוה"] ∧
     (words.drop 41).take 7 = ["הכונס", "את", "הבתולה", "פטור", "ואת", "האלמנה", "חייב"]) ∧
    (exemptShema e true ≠ exemptShema e false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ShemaPostureAndTheWeddingException
