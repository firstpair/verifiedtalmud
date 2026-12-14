import VerifiedTalmud.Catalog
/-! 4a:17–18. The flags mark a living subject, a vow naming the whole person, and a vow naming a part on which life depends. Here the part is not vital. A vital part counts as the person; the dead are excluded. -/
namespace Talmud.ValuationOfWholeAndVital
open Catalog

def paragraph17 : List String := ["דת\"ר", "בערכך", "להביא", "ערך", "סתום", "ד\"א", "בערכך", "ערך", "כולו", "הוא", "נותן", "ולא", "ערך", "אברים"]
def paragraph18 : List String := ["יכול", "שאני", "מוציא", "אף", "דבר", "שהנשמה", "תלויה", "בו", "ת\"ל", "נפשות", "נפשות", "ולא", "המת"]

def words : List String := paragraph17 ++ paragraph18
abbrev valuated (alive wholePerson vitalPart : Bool) := alive && (wholePerson || vitalPart)

theorem textualCase (w : Bool) :
    ((words.drop 7).take 7 = ["ערך", "כולו", "הוא", "נותן", "ולא", "ערך", "אברים"]) ∧
    (valuated true w false = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    ((words.drop 14).take 8 = ["יכול", "שאני", "מוציא", "אף", "דבר", "שהנשמה", "תלויה", "בו"]) ∧
    (valuated true false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ValuationOfWholeAndVital
