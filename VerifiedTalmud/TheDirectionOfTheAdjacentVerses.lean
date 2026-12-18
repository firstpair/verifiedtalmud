import VerifiedTalmud.Catalog
/-! 60a:1. The question at Sanhedrin 59b:25 explicitly asks for Rabbi Shimon’s reason. The continuation takes inclusion in the second prohibition as the premise and inclusion in the first as the conclusion. A logical counterexample distinguishes the direction of Rabbi Shimon’s argument. It asserts no actual class exempt from the second prohibition. -/
namespace Talmud.TheDirectionOfTheAdjacentVerses
open Catalog

def words : List String := ["(שמות", "כב,", "יז)", "מכשפה", "לא", "תחיה", "וכתיב", "(שמות", "כב,", "יח)", "כל", "שוכב", "עם", "בהמה", "מות", "יומת", "כל", "שישנו", "בכלל", "כל", "שוכב", "עם", "בהמה", "ישנו", "בכלל", "מכשפה", "לא", "תחיה:"]

abbrev inclusion1538 (second first : Prop) := second → first
def inPassage (p : Person) : Bool := [«shimon-bar-yochai»].contains p

theorem textualCase (second first : Prop) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 12 = ["כל", "שישנו", "בכלל", "כל", "שוכב", "עם", "בהמה", "ישנו", "בכלל", "מכשפה", "לא", "תחיה:"]) ∧
    (inclusion1538 second first → second → first) := by
  refine ⟨by decide, ?_⟩
  intro h hs
  exact h hs

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 3 = ["מכשפה", "לא", "תחיה"] ∧
     (words.drop 16).take 12 = ["כל", "שישנו", "בכלל", "כל", "שוכב", "עם", "בהמה", "ישנו", "בכלל", "מכשפה", "לא", "תחיה:"]) ∧
    (inclusion1538 False True ∧ ¬ inclusion1538 True False) := by
  refine ⟨by decide, ?_⟩
  unfold inclusion1538
  simp

end Talmud.TheDirectionOfTheAdjacentVerses
