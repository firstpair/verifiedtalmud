import VerifiedTalmud.Catalog
/-! 18b:7–8. The flags mark that the mishna is superfluous and that only Rabbi Shimon’s view needs it. Rav Oshaya (רב אושעיא) and Rabbi Shimon (written ר״ש) are left unnamed: the first may be Rav Hoshaya, and the second is an abbreviation. The flags mark that the levirate marriage came before the brother’s birth and that the birth came first. The Rabbis forbid in either case, a fortiori the second. -/
namespace Talmud.ShimonDifferedEvenOnTheFirst
open Catalog

def paragraph7 : List String := ["גמ׳", "אמר", "רב", "אושעיא", "חלוק", "היה", "ר\"ש", "אף", "בראשונה", "ממאי", "מדקתני", "משנה", "יתירה"]
def paragraph8 : List String := ["בבא", "דרישא", "למאן", "קתני", "לה", "אילימא", "לרבנן", "השתא", "יבם", "ולבסוף", "נולד", "דכי", "אשכחה", "בהתירא", "אשכחה", "אסרי", "רבנן", "נולד", "ואח\"כ", "יבם", "מיבעיא", "אלא", "לאו", "לר\"ש", "איצטריך"]

def words : List String := paragraph7 ++ paragraph8
abbrev differsInFirst (extraMishna needsShimon : Bool) : Bool := extraMishna && needsShimon
abbrev rabbisForbid (marriedBefore bornBefore : Bool) : Bool := marriedBefore || bornBefore

theorem textualCase (e s : Bool) :
    ((words.drop 11).take 2 = ["משנה", "יתירה"]) ∧
    (differsInFirst e s = true ↔ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (m b : Bool) :
    ((words.drop 21).take 9 = ["יבם", "ולבסוף", "נולד", "דכי", "אשכחה", "בהתירא", "אשכחה", "אסרי", "רבנן"]) ∧
    (rabbisForbid m b = true ↔ m = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.ShimonDifferedEvenOnTheFirst
