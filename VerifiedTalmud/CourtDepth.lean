import VerifiedTalmud.Catalog
/-! 24a:8–9. Distinguish depth of consecration from suitability of the exposed surface for service. The latter remains open. -/
namespace Talmud.CourtDepth
open Catalog

def sanctified (p : Person) (_depth : Nat) := p = «king-david»
def suitable (p : Person) (depth : Nat) (normal : Bool) := sanctified p depth ∧ normal = true
theorem openQuestion (n : Nat) : sanctified «king-david» n ∧ suitable «king-david» n true ∧ ¬ suitable «king-david» n false := by
  simp [sanctified,suitable]
theorem cannotInfer : ¬ ∃ f : Nat → Prop, ∀ n b, f n ↔ suitable «king-david» n b := by
  rintro ⟨f,h⟩
  exact (openQuestion 1).2.2 ((h 1 false).mp ((h 1 true).mpr (openQuestion 1).2.1))

end Talmud.CourtDepth
