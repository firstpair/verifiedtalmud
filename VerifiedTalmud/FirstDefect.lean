import VerifiedTalmud.Catalog

namespace Talmud.FirstDefect
open Catalog

/- SOURCE: Gittin 24b:15–16.
MODELING: Compare collateral disqualification from the invalid documents enumerated in the Mishnah. Number them from one, with zero representing no document. -/

def firstDefect (p : Person) (index : Nat) :=
 (p=rav ∧ (1<index)) ∨ (p=«shmuel-(amora)» ∧ (0<index))

theorem contrast (index : Nat) : firstDefect «shmuel-(amora)» index ∧ ¬firstDefect rav index ↔ index=1 := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold firstDefect; grind

theorem intersection (index : Nat) : ¬firstDefect rav index ∧ ¬firstDefect «shmuel-(amora)» index ↔ index=0 := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold firstDefect; grind

end Talmud.FirstDefect
