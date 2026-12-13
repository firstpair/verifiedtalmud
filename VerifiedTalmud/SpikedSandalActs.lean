import VerifiedTalmud.Catalog
/-! 15a:4. Model Abaye’s distinction and his argument against a redundant prohibition. -/
namespace Talmud.SpikedSandalActs
open Catalog

inductive Act where | move | wear | send deriving DecidableEq
def ok (p : Person) (a : Act) := p = «abaye» ∧ a = .move
theorem partition (a : Act) : ¬ ok «abaye» a ↔ a = .wear ∨ a = .send := by
  cases a <;> simp [ok]
theorem redundant (allowed : Act → Prop) (prereq : allowed .send → allowed .move)
    (ban : ¬ allowed .move) : (¬ allowed .send) ∧ (allowed .move ↔ ¬ ok «abaye» .move) := by
  exact ⟨fun s => ban (prereq s),iff_of_false ban (by simp [ok])⟩

end Talmud.SpikedSandalActs
