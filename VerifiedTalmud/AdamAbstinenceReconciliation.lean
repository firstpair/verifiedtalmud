import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 18b:10-12. Rabbi Meir’s account of Adam’s abstinence is reconciled with the other report by involuntary events.
MODEL: Within the shared interval suppose events in the first account arise voluntarily or involuntarily. Abstinence excludes the former route.
-/
namespace Talmud.AdamAbstinenceReconciliation
open Catalog

def test (v w : Person) (e u i : Prop) := v=«rabbi-meir» ∧ w=«adam» ∧ ((e ↔ u ∨ i) ∧ ¬u)

theorem criterion (u i : Prop) :
    test «rabbi-meir» «adam» True u i ↔ ¬u ∧ i := by
  simp [test,«rabbi-meir»,«adam»] at * <;> grind

theorem boundary (e u : Prop) :
    test «rabbi-meir» «adam» e u False ↔ ¬e ∧ ¬u := by
  simp [test,«rabbi-meir»,«adam»] at * <;> grind

end Talmud.AdamAbstinenceReconciliation
