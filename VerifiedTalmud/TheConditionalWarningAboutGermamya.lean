import VerifiedTalmud.Catalog
/-! 6b:1. Read the continuation of 6a as a conditional within the exposition. No historical identification of the group is needed. A sufficient condition for ruin need not be necessary. The exposition does not assert the converse. -/
namespace Talmud.TheConditionalWarningAboutGermamya
open Catalog

def words : List String := ["גרממיא", "של", "אדום", "שאלמלי", "הן", "יוצאין", "מחריבין", "כל", "העולם", "כולו"]

abbrev warning1580 (departure ruin : Prop) := departure → ruin

theorem textualCase (d r : Prop) :
    ((words.drop 3).take 7 = ["שאלמלי", "הן", "יוצאין", "מחריבין", "כל", "העולם", "כולו"]) ∧
    (warning1580 d r → ¬ r → ¬ d) := by
  refine ⟨by decide, ?_⟩
  intro h hn hd
  exact hn (h hd)

theorem consequence  :
    ((words.drop 0).take 10 = ["גרממיא", "של", "אדום", "שאלמלי", "הן", "יוצאין", "מחריבין", "כל", "העולם", "כולו"]) ∧
    (¬ (∀ d r : Prop, warning1580 d r → ¬ d → ¬ r)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h False True (fun _ => trivial) (fun x => x) trivial

end Talmud.TheConditionalWarningAboutGermamya
