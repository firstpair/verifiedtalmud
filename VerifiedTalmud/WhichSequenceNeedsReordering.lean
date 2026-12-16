import VerifiedTalmud.Catalog
/-! 71a:10. Model two disputed events by their relative order. When the accounts disagree, reversing either account alone reconciles them. The objection demands an independent reason to choose. For opposite starting orders, agreement requires exactly one reversal. Abaye supplies textual evidence for a choice in the following paragraph. -/
namespace Talmud.WhichSequenceNeedsReordering
open Catalog

def words : List String := ["ומאי", "חזית", "דמשבשת", "קראי", "שביש", "מתניתא"]

abbrev agree970 (verseFirst mishnaFirst swapVerse swapMishna : Bool) := (verseFirst != swapVerse) = (mishnaFirst != swapMishna)

theorem textualCase (v m : Bool) :
    ((words.drop 0).take 4 = ["ומאי", "חזית", "דמשבשת", "קראי"]) ∧
    (v ≠ m → agree970 v m true false ∧ agree970 v m false true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases m <;> decide

theorem consequence (v m a b : Bool) :
    ((words.drop 4).take 2 = ["שביש", "מתניתא"]) ∧
    (v ≠ m → (agree970 v m a b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases m <;> cases a <;> cases b <;> decide

end Talmud.WhichSequenceNeedsReordering
