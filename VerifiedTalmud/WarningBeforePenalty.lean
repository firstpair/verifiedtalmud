import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 56b:2. Rabbi Yose argues back from punishment to warning in the passage’s enumerated practices.
MODEL: Model a universal prerequisite and its application to two representative members. The implication runs from the penalty to warning and does not supply a converse.
-/
namespace Talmud.WarningBeforePenalty
open Catalog

def test (v : Person) (p a q b : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((p → a) ∧ (q → b))

theorem criterion (p a q b : Prop) (h : test «rabbi-yose-b-chalafta» p a q b) (s : p ∨ q) (t : ¬a) :
    q ∧ b ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-yose-b-chalafta» True a True b ∧ test «rabbi-yose-b-chalafta» False a False b) ↔ a ∧ b := by
  simp [test] at * <;> grind

end Talmud.WarningBeforePenalty
