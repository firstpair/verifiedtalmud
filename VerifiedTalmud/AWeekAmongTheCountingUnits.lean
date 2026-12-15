import VerifiedTalmud.Catalog
/-! 5a:5. The count includes weeks. Model the proposed windows by one day and one week, starting with the festival itself. The festival name reinforces the week unit. Counting from one, the additional days are two through seven. -/
namespace Talmud.AWeekAmongTheCountingUnits
open Catalog

def words : List String := ["אימא", "עצרת", "חד", "יומא", "אמר", "רבא", "אטו", "עצרת", "יומי", "מנינן", "שבועי", "לא", "מנינן", "והאמר", "מר", "מצוה", "למימני", "יומי", "ומצוה", "למימני", "שבועי", "ועוד", "חג", "שבועות", "כתיב"]

abbrev days (weeks : Bool) := if weeks then 7 else 1
abbrev withinWindow (weeks : Bool) (ordinal : Nat) := 1 ≤ ordinal ∧ ordinal ≤ days weeks

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אימא", "עצרת", "חד", "יומא"] ∧
     (words.drop 15).take 6 = ["מצוה", "למימני", "יומי", "ומצוה", "למימני", "שבועי"]) ∧
    (withinWindow false 1 ∧ ¬ withinWindow false 2 ∧ withinWindow true 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["ועוד", "חג", "שבועות", "כתיב"]) ∧
    ((withinWindow true n ∧ ¬ withinWindow false n) ↔ 2 ≤ n ∧ n ≤ 7) := by
  refine ⟨by decide, ?_⟩
  simp [withinWindow, days] <;> omega

end Talmud.AWeekAmongTheCountingUnits
