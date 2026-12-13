import VerifiedTalmud.Catalog
/-! Bava Batra 109b:11–13. Two examples in R. Elazar’s comparison.
The relation records the father of the bride and the descendant mentioned,
not a universal thesis about descendants. Putiel is left open between the
two derivations in paragraph 12, before the ensuing resolution. -/
namespace Talmud.MarriageComparison
open Catalog

def exampleOf (h f d : Person) :=
  (h = «moses» ∧ f = «yitro» ∧ d = «yehonatan-ben-gershom») ∨ (h = «aaron» ∧ f = «amminadab» ∧ d = «pinchas»)
def reading (name ancestor : Person) := name = «putiel» ∧ (ancestor = «yitro» ∨ ancestor = «joseph»)
theorem first (f d : Person) : exampleOf «moses» f d ↔ f = «yitro» ∧ d = «yehonatan-ben-gershom» := by
  simp [exampleOf, show «moses» ≠ «aaron» by decide]
theorem second (h f : Person) : exampleOf h f «pinchas» ↔ h = «aaron» ∧ f = «amminadab» := by
  simp [exampleOf, show «pinchas» ≠ «yehonatan-ben-gershom» by decide]
theorem separate (h f : Person) (a : exampleOf h f «pinchas») : f ≠ «yitro» := by
  rw [((second h f).mp a).2]
  decide
theorem alternatives : ∃ a b, reading «putiel» a ∧ reading «putiel» b ∧ a ≠ b :=
  ⟨«yitro», «joseph», by simp [reading], by simp [reading], by decide⟩

end Talmud.MarriageComparison
