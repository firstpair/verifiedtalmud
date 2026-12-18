import VerifiedTalmud.Catalog
/-! 152b:4. The spirit was given in purity, which the first flag records. Returning it as given means returning it in purity. In the parable the wise servants store the garments and the foolish ones work in them. The model ignores everything except whether the garments were used for work. -/
namespace Talmud.ReturnTheSpiritAsGiven
open Catalog

def words : List String := ["ת\"ר", "(קהלת", "יב,", "ז)", "והרוח", "תשוב", "אל", "האלהים", "אשר", "נתנה", "תנה", "לו", "כמו", "שנתנה", "לך", "בטהרה", "אף", "אתה", "בטהרה", "משל", "למלך", "ב\"ו", "שחלק", "בגדי", "מלכות", "לעבדיו", "פקחין", "שבהן", "קיפלום", "והניחום", "בקופסא", "טפשים", "שבהן", "הלכו", "ועשו", "בהן", "מלאכה", "לימים", "ביקש", "המלך", "את", "כליו", "פקחין", "שבהן", "החזירום", "לו", "כשהן", "מגוהצין", "טפשין", "שבהן", "החזירום", "לו", "כשהן", "מלוכלכין", "שמח", "המלך", "לקראת", "פקחין", "וכעס", "לקראת", "טפשין"]

abbrev returned2165 (worked : Bool) := !worked
abbrev asGiven2165 (received restored : Bool) := received == restored

theorem textualCase (b : Bool) :
    ((words.drop 10).take 9 = ["תנה", "לו", "כמו", "שנתנה", "לך", "בטהרה", "אף", "אתה", "בטהרה"]) ∧
    (asGiven2165 true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    ((words.drop 26).take 5 = ["פקחין", "שבהן", "קיפלום", "והניחום", "בקופסא"] ∧
     (words.drop 31).take 6 = ["טפשים", "שבהן", "הלכו", "ועשו", "בהן", "מלאכה"]) ∧
    (asGiven2165 true (returned2165 w) = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReturnTheSpiritAsGiven
