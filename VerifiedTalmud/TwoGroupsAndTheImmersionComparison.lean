import VerifiedTalmud.Catalog
/-! 57a:8–11. Use the proposed reconciliation for circumcised persons. Purchased denotes the first group and false denotes sons of maidservants. Track wine prohibition under the final reading of the comparison. -/
namespace Talmud.TwoGroupsAndTheImmersionComparison
open Catalog

def paragraph8 : List String := ["קתני", "מיהת", "גדולים", "אין", "קטנים", "לא", "תרגמה", "אבני", "שפחות"]
def paragraph9 : List String := ["הא", "וכן", "קאמר", "ארוקן", "ומדרסן"]
def paragraph10 : List String := ["הניחא", "למאן", "דאמר", "טמא", "אלא", "למ\"ד", "טהור", "מאי", "איכא", "למימר"]
def paragraph11 : List String := ["הא", "קמ\"ל", "עבדים", "דומיא", "דבני", "שפחות", "מה", "בני", "שפחות", "מלו", "ולא", "טבלו", "הוא", "דעושין", "יין", "נסך", "מלו", "וטבלו", "לא", "אף", "עבדים", "כן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev contact (purchased adult immersed : Bool) := (purchased || adult) && !immersed

theorem textualCase (p i : Bool) :
    ((words.drop 2).take 7 = ["גדולים", "אין", "קטנים", "לא", "תרגמה", "אבני", "שפחות"]) ∧
    (contact p true i ≠ contact p false i ↔ p = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence (p i : Bool) :
    ((words.drop 30).take 16 = ["מה", "בני", "שפחות", "מלו", "ולא", "טבלו", "הוא", "דעושין", "יין", "נסך", "מלו", "וטבלו", "לא", "אף", "עבדים", "כן"]) ∧
    (contact p true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.TwoGroupsAndTheImmersionComparison
