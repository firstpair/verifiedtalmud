import VerifiedTalmud.Catalog
/-! 27a:2–3. The first flag marks an oath about an optional matter, the second a matter where the Torah treats a negative oath like a positive one. For an optional matter one is liable. The catalog has two identical entries for Rabbi Yehuda ben Beteira, so he is left unnamed. For an optional matter the Torah made a negative oath like a positive one; for a mitzva it did not, so the oath to annul a mitzva brings no offering. -/
namespace Talmud.NoOfferingForTheOathAgainstAMitzva
open Catalog

def paragraph2 : List String := ["א\"ר", "יהודה", "בן", "בתירא", "מה", "אם", "הרשות", "שאינו", "מושבע", "עליו", "מהר", "סיני", "הרי", "הוא", "חייב", "עליו", "מצוה", "שהוא", "מושבע", "עליה", "מהר", "סיני", "אינו", "דין", "שיהא", "חייב", "עליה"]
def paragraph3 : List String := ["אמרו", "לו", "לא", "אם", "אמרת", "בשבועת", "הרשות", "שכן", "עשה", "בה", "לאו", "כהן", "תאמר", "בשבועת", "מצוה", "שלא", "עשה", "בה", "לאו", "כהן", "שאם", "נשבע", "לבטל", "ולא", "ביטל", "פטור:"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableForOath (optionalMatter negativeLikePositive : Bool) : Bool := optionalMatter && negativeLikePositive

theorem textualCase  :
    ((words.drop 4).take 12 = ["מה", "אם", "הרשות", "שאינו", "מושבע", "עליו", "מהר", "סיני", "הרי", "הוא", "חייב", "עליו"]) ∧
    (liableForOath true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 34).take 5 = ["שכן", "עשה", "בה", "לאו", "כהן"]) ∧
    (liableForOath false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NoOfferingForTheOathAgainstAMitzva
