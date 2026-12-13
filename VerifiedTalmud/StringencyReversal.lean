import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24a:10-11. Rabbi Hiyya objects that assigning childbirth impurity also grants days of purity.
MODEL: Use two disjoint phases and record only the childbirth rule’s incremental restrictions. Recognition r adds the first restriction and removes the second in the comparison case. A dominant ruling cannot remove either restriction.
-/
namespace Talmud.StringencyReversal
open Catalog

def test (v : Person) (r i j : Prop) := v=«rabbi-chiyya» ∧ ((i ↔ r) ∧ (j ↔ ¬r))

theorem criterion (r i j k l p : Prop) (q : test «rabbi-chiyya» r i j) (h : test «rabbi-chiyya» k l p) :
    ((i → l) ∧ (j → p)) ↔ (r ↔ k) := by
  simp [test] at * <;> grind

theorem boundary (i j k l : Prop) (a : test «rabbi-chiyya» True i j) (b : test «rabbi-chiyya» False k l) :
    (i ∧ ¬k) ∧ (l ∧ ¬j) := by
  simp [test] at * <;> grind

end Talmud.StringencyReversal
