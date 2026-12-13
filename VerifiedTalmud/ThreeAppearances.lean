import VerifiedTalmud.Catalog

namespace Talmud.ThreeAppearances
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:1:12.
MODELING: Take the verse's three annual appearances for an otherwise obligated person with no other master, counting each slot once. Rabbi Yehoshua ben Levi's analogy concerns fulfilled occasions. -/

def slots (years : Nat) (due : Nat) (completed : Nat) (missed : Nat) := due=3*years ∧ completed+missed=due

theorem fullCompletion (years : Nat) (due : Nat) (completed : Nat) (missed : Nat) : slots years due completed missed → (completed=3*years ↔ missed=0) := by
  unfold slots at *
  grind

theorem averageCoverage (years : Nat) (due : Nat) (completed : Nat) (missed : Nat) : slots years due completed missed → (2*years<completed ↔ missed<years) := by
  unfold slots at *
  grind

end Talmud.ThreeAppearances
