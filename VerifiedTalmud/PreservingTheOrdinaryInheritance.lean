import VerifiedTalmud.Catalog
/-! 52b:15–17. For this institution combine the marriage contract restriction to land with inheritance of property still held. Model two maternal contract amounts in whole dinars and an estate already restricted to eligible assets. -/
namespace Talmud.PreservingTheOrdinaryInheritance
open Catalog

def paragraph15 : List String := ["בת", "בין", "הבנים", "נמי", "תירות", "כנחלה", "שויוה", "רבנן"]
def paragraph16 : List String := ["בת", "בין", "הבנות", "תירות", "לא", "פלוג", "רבנן", "ותיגבי", "ממטלטלי", "ככתובה", "שויוה", "רבנן"]
def paragraph17 : List String := ["תטרוף", "ממשעבדי", "ירתון", "תנן", "ואימא", "אף", "על", "גב", "דליכא", "מותר", "דינר", "במקום", "דקא", "מיעקרא", "נחלה", "דאורייתא", "לא", "תקינו", "רבנן"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev surplusDinar (estate first second : Nat) := first + second + 1 ≤ estate
abbrev inheritable (land unsold : Bool) := land && unsold

theorem textualCase (l u : Bool) :
    ((words.drop 15).take 5 = ["ותיגבי", "ממטלטלי", "ככתובה", "שויוה", "רבנן"] ∧
     (words.drop 20).take 4 = ["תטרוף", "ממשעבדי", "ירתון", "תנן"]) ∧
    (inheritable l u = true ↔ l = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem consequence (n a b : Nat) :
    ((words.drop 25).take 6 = ["אף", "על", "גב", "דליכא", "מותר", "דינר"] ∧
     (words.drop 31).take 8 = ["במקום", "דקא", "מיעקרא", "נחלה", "דאורייתא", "לא", "תקינו", "רבנן"]) ∧
    (¬ surplusDinar n a b ∧ surplusDinar (n+1) a b ↔ n = a+b) := by
  refine ⟨by decide, ?_⟩
  unfold surplusDinar
  omega

end Talmud.PreservingTheOrdinaryInheritance
