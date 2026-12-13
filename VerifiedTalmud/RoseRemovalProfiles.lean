import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:1:4. The rose illustrates three distinct combinations of seventh-year status and removal for plant parts and proceeds.
MODEL: Classify a part or its proceeds by the pair of duties observed in the leaf, middle portion and root. Do not decide the botanical identity of the middle portion.
-/
namespace Talmud.RoseRemovalProfiles
open Catalog

def test (s r : Prop) := (s ∧ r) ∨ (s ∧ ¬r) ∨ (¬s ∧ ¬r)

theorem criterion (s r : Prop) :
    test s r ↔ (r → s) := by
  simp [test] at * <;> grind

theorem boundary (s r : Prop) (q : test s r) :
    ((test r s ↔ (s ↔ r)) ∧ (¬test r s ↔ s ∧ ¬r)) := by
  simp [test] at * <;> grind

end Talmud.RoseRemovalProfiles
