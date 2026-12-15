import VerifiedTalmud.Catalog
/-! 107b:5. Follow the parenthesized Yosei reading of the aligned edition. Assume the vegetables are snack portions before the evening meal. Among these examples both small servings qualify. The allowance does not extend to a full meal. -/
namespace Talmud.DippingBeforeThePassoverMeal
open Catalog

def words : List String := ["אמר", "רבי", "(יוסי)", "אבל", "מטביל", "הוא", "במיני", "תרגימא", "ר'", "יצחק", "מטביל", "בירקי", "תניא", "נמי", "הכי", "השמש", "מטביל", "בבני", "מעיין", "ונותנן", "לפני", "האורחים"]

inductive Food where | vegetables | entrails | meal deriving DecidableEq
open Food
abbrev snack (f : Food) := f ≠ meal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "(יוסי)"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 8).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבי", "(יוסי)", "אבל", "מטביל", "הוא", "במיני", "תרגימא"] ∧
     (words.drop 8).take 4 = ["ר'", "יצחק", "מטביל", "בירקי"]) ∧
    («rabbi-yose-b-chalafta» ≠ «rabbi-yitzhak» ∧ snack vegetables ∧ ¬ snack meal) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Food) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 12).take 10 = ["תניא", "נמי", "הכי", "השמש", "מטביל", "בבני", "מעיין", "ונותנן", "לפני", "האורחים"]) ∧
    (snack f ↔ f = vegetables ∨ f = entrails) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DippingBeforeThePassoverMeal
