import VerifiedTalmud.Catalog
/-! 25a:1. Fix the other conditions of the stated emancipation rule. The first flag denotes the loss described in this passage. Use alignment with the row of fingers as the criterion of countability in the aligned edition. -/
namespace Talmud.TheCountableExtraFinger
open Catalog

def words : List String := ["יתרת", "וחתכה", "עבד", "יוצא", "בהן", "לחירות", "אמר", "רב", "הונא", "והוא", "שנספרת", "על", "גב", "היד:"]

abbrev qualifies (lost aligned : Bool) := lost && aligned

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["יתרת", "וחתכה", "עבד", "יוצא", "בהן", "לחירות"]) ∧
    (qualifies l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 5 = ["והוא", "שנספרת", "על", "גב", "היד:"]) ∧
    (qualifies l a ≠ l ↔ l = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

end Talmud.TheCountableExtraFinger
