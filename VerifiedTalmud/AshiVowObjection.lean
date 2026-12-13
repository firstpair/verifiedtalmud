import VerifiedTalmud.Catalog
/-! 79a:8. OBJECTION Rav Ashi quotes the two cases of ignorance after the day of hearing has passed. -/
namespace Talmud.AshiVowObjection
open Catalog

inductive Gap where | authority | thisVow deriving DecidableEq
def later (p : Option Person) (g : Gap) := g = .authority ∨ p = none

theorem common (g : Gap) : (later (some «rabbi-meir») g ∧ later none g) ↔ g = .authority := by
  simp [later]

theorem dispute (g : Gap) : (later none g ∧ ¬ later (some «rabbi-meir») g) ↔ g = .thisVow := by
  cases g <;> simp [later]

end Talmud.AshiVowObjection
