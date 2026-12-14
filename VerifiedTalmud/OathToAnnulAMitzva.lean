import VerifiedTalmud.Catalog
/-! 25b:1–2. The first flag marks an oath concerning a mitzva, the second Rabbi Yehuda ben Beteira’s view. The mishna exempts him; Rabbi Yehuda ben Beteira argues a fortiori from an optional oath that he should be liable. He is not named here, since the catalog has two entries of that name. For an optional oath the Torah made the negative like the positive; for a mitzva it did not. An optional oath binds on every view. -/
namespace Talmud.OathToAnnulAMitzva
open Catalog

def paragraph1 : List String := ["דרבי", "יהודה", "בן", "בתירא", "ורבנן", "קמיפלגי", "דתנן", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "פטור", "לקיים", "את", "המצוה", "ולא", "קיים", "פטור", "שהיה", "בדין", "שיהא", "חייב", "כדברי", "ר'", "יהודה", "בן", "בתירא", "דאמר", "רבי", "יהודה", "בן", "בתירא", "ומה", "אם", "הרשות", "שאינו", "מושבע", "עליה", "מהר", "סיני", "הרי", "הוא", "חייב", "עליה", "מצוה", "שמושבע", "עליה", "מהר", "סיני", "אינו", "דין", "שיהא", "חייב", "עליה"]
def paragraph2 : List String := ["אמרו", "לו", "לא", "אם", "אמרת", "בשבועת", "הרשות", "שכן", "עשה", "בה", "לאו", "כהן", "תאמר", "בשבועת", "מצוה", "שכן", "לא", "עשה", "בה", "לאו", "כהן"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (mitzvaOath byBenBeteira : Bool) := !mitzvaOath || byBenBeteira

theorem textualCase (b : Bool) :
    ((words.drop 7).take 7 = ["נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "פטור"]) ∧
    (liable true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 63).take 5 = ["שכן", "עשה", "בה", "לאו", "כהן"]) ∧
    (liable false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OathToAnnulAMitzva
