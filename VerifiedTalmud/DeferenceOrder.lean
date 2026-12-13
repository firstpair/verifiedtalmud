import VerifiedTalmud.Catalog

namespace Talmud.DeferenceOrder
open Catalog

/- SOURCE: Bava Kamma 80b:1–2.
MODELING: Distinct sequential positions. Rav’s courtesy toward Shmuel is distinguished from the two strict precedence constraints. -/

def orderly (p : Person) (teacher : Nat) (assi : Nat) (shmuel : Nat) := p=«shmuel-(amora)» ∧ teacher<assi ∧ assi<shmuel

theorem courtesyCycle (teacher : Nat) (assi : Nat) (shmuel : Nat) : orderly «shmuel-(amora)» teacher assi shmuel → ¬shmuel<teacher := by
  unfold orderly at *
  grind

theorem uniqueArrangement (teacher : Nat) (assi : Nat) (shmuel : Nat) : orderly «shmuel-(amora)» teacher assi shmuel → shmuel<3 → teacher=0 ∧ assi=1 ∧ shmuel=2 := by
  unfold orderly at *
  grind

end Talmud.DeferenceOrder
