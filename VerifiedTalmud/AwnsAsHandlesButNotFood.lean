import VerifiedTalmud.Catalog
/-! 119b:24. Model a group that can support the stalk. The translation identifies Ela and Ilai here without resolving numbered catalog namesakes. Keep the ability to convey impurity separate from the grain counted toward the minimum. -/
namespace Talmud.AwnsAsHandlesButNotFood
open Catalog

def words : List String := ["והיכא", "אתמר", "דר'", "אלעא", "אהא", "מלאי", "שבשבלים", "מיטמאין", "ומטמאין", "ואינן", "מצטרפין", "מלאי", "למאי", "חזי", "אמר", "רבי", "אלעאי", "במלאי", "שבין", "המלאים"]

abbrev handle (grouped secure : Bool) := grouped && secure
abbrev foodMeasure (grain _awns : Nat) := grain

theorem textualCase (g s : Bool) :
    ((words.drop 11).take 9 = ["מלאי", "למאי", "חזי", "אמר", "רבי", "אלעאי", "במלאי", "שבין", "המלאים"]) ∧
    (handle g s = true ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (g m a : Nat) :
    ((words.drop 5).take 6 = ["מלאי", "שבשבלים", "מיטמאין", "ומטמאין", "ואינן", "מצטרפין"]) ∧
    (g < m → foodMeasure g a < m) := by
  refine ⟨by decide, ?_⟩
  unfold foodMeasure; omega

end Talmud.AwnsAsHandlesButNotFood
