import VerifiedTalmud.Catalog
/-! 4b:3–4. A doubt in a private domain is impure only for something that has the awareness to be asked; anything without that awareness is pure in either domain. The first flag is a private domain; the second that the item can be asked. Here the impurity is only rabbinic, so the strict rule for doubts in a private domain does not apply. The first flag is that the impurity is rabbinic; the second that the doubt arose in a private domain. -/
namespace Talmud.UncertainLoafOfRabbinicImpurity
open Catalog

def paragraph3 : List String := ["מכדי", "האי", "ככר", "ספק", "טומאה", "ברה\"י", "הוא", "וכל", "ספק", "טומאה", "ברה\"י", "ספקה", "טמא", "משום", "דהוי", "דבר", "שאין", "בו", "דעת", "לישאל", "וכל", "דבר", "שאין", "בו", "דעת", "לישאל", "בין", "ברה\"ר", "בין", "ברשות", "היחיד", "ספקו", "טהור"]
def paragraph4 : List String := ["ואב\"א", "הכא", "בטומאה", "דרבנן", "דיקא", "נמי", "דקתני", "מדף", "כדכתיב", "(ויקרא", "כו:לו)", "עלה", "נדף"]

def words : List String := paragraph3 ++ paragraph4
abbrev doubtImpure (privateDomain canBeAsked : Bool) : Bool := privateDomain && canBeAsked
abbrev lenient (rabbinicImpurity privateDomain : Bool) : Bool := rabbinicImpurity || !privateDomain

theorem textualCase (p : Bool) :
    ((words.drop 20).take 13 = ["וכל", "דבר", "שאין", "בו", "דעת", "לישאל", "בין", "ברה\"ר", "בין", "ברשות", "היחיד", "ספקו", "טהור"]) ∧
    (doubtImpure true true = true ∧ doubtImpure p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 33).take 4 = ["ואב\"א", "הכא", "בטומאה", "דרבנן"]) ∧
    (lenient true p = true ∧ lenient false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UncertainLoafOfRabbinicImpurity
