import VerifiedTalmud.Catalog
/-! 48b:18. Fix the later loan after the Sabbatical Year and consider the prior relationship named for its eve. Assume the baraita supplies an eligible extension from a rabbinic oath in the specified cases. -/
namespace Talmud.TheExtensionAfterTheSabbaticalYear
open Catalog

def words : List String := ["הא", "בהדיא", "קתני", "לה", "נעשה", "לו", "שותף", "או", "אריס", "ערב", "שביעית", "ולמוצאי", "שביעית", "לוה", "הימנו", "מגלגלין", "ש\"מ", "מגלגלין", "בדרבנן", "ש\"מ"]

inductive PriorRole where | partner | sharecropper deriving DecidableEq
abbrev citedRole (r : PriorRole) := r = .partner ∨ r = .sharecropper

theorem textualCase (r : PriorRole) :
    ((words.drop 4).take 11 = ["נעשה", "לו", "שותף", "או", "אריס", "ערב", "שביעית", "ולמוצאי", "שביעית", "לוה", "הימנו"]) ∧
    (citedRole r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (extendable : PriorRole → Prop) (h : ∀ r, citedRole r → extendable r) :
    ((words.drop 15).take 5 = ["מגלגלין", "ש\"מ", "מגלגלין", "בדרבנן", "ש\"מ"]) ∧
    (¬ (∀ r, ¬ extendable r)) := by
  refine ⟨by decide, ?_⟩
  intro ban; exact ban .partner (h _ (Or.inl rfl))

end Talmud.TheExtensionAfterTheSabbaticalYear
