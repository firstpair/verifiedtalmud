import VerifiedTalmud.Catalog
/-! 52b:13–14. The flag is Rabbi Shimon’s view, the number the cubits outside the limit. The first tanna forbids even one cubit; Rabbi Shimon allows up to fifteen. ר״ש in the mishna is taken to be Rabbi Shimon bar Yoḥai. The surveyors set the limit short of its true end because of those who err in measuring, so a few cubits beyond the marked limit are still within it. -/
namespace Talmud.FifteenCubitsBeyondTheLimit
open Catalog

def paragraph13 : List String := ["מתני׳", "מי", "שהחשיך", "חוץ", "לתחום", "אפילו", "אמה", "אחת", "לא", "יכנס", "ר\"ש", "אומר", "אפילו", "חמש", "עשרה", "אמות", "יכנס", "שאין", "המשוחות", "ממצין", "את", "המדות", "מפני", "הטועין:"]
def paragraph14 : List String := ["גמ׳", "תנא", "מפני", "טועי", "המדה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayEnter (simeonView : Bool) (cubits : Nat) : Bool := decide (cubits = 0) || (simeonView && decide (cubits ≤ 15))

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["אפילו", "חמש", "עשרה", "אמות", "יכנס"]) ∧
    (mayEnter false 1 = false ∧ mayEnter true 15 = true ∧ mayEnter true 16 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 3 = ["תנא", "מפני", "טועי"]) ∧
    (mayEnter s 0 = true ∧ mayEnter s 1 = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FifteenCubitsBeyondTheLimit
