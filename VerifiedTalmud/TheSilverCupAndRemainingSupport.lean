import VerifiedTalmud.Catalog
/-! 98a:2. Represent the cup by a positive amount below the marriage settlement. Assume the remaining balance preserves the claim. Compare the two readings of partial payment with other eligibility conditions held fixed. -/
namespace Talmud.TheSilverCupAndRemainingSupport
open Catalog

def words : List String := ["ההיא", "איתתא", "דתפסה", "כסא", "דכספא", "בכתובתה", "קתבעה", "מזוני", "אתאי", "לקמיה", "דרבא", "אמר", "להו", "ליתמי", "זילו", "הבו", "לה", "מזונות", "לית", "דחש", "להא", "דר'", "שמעון", "דאמר", "לא", "אמרינן", "מקצת", "כסף", "ככל", "כסף"]

abbrev support (partCounts : Bool) (paid due : Nat) := paid < due ∧ (paid = 0 ∨ partCounts = true)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["דרבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 1 = ["שמעון"]) else
  false

theorem textualCase (p d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["דתפסה", "כסא", "דכספא", "בכתובתה"] ∧
     (words.drop 10).take 8 = ["דרבא", "אמר", "להו", "ליתמי", "זילו", "הבו", "לה", "מזונות"]) ∧
    (0 < p → p < d → support true p d) := by
  refine ⟨by decide, ?_⟩
  simp [support]

theorem consequence (p d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 5 = ["לית", "דחש", "להא", "דר'", "שמעון"] ∧
     (words.drop 24).take 6 = ["לא", "אמרינן", "מקצת", "כסף", "ככל", "כסף"]) ∧
    ((support true p d ∧ ¬ support false p d) ↔ 0 < p ∧ p < d) := by
  refine ⟨by decide, ?_⟩
  simp [support]; omega

end Talmud.TheSilverCupAndRemainingSupport
