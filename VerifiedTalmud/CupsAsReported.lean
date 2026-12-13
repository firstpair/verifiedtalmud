import VerifiedTalmud.Catalog

namespace Talmud.CupsAsReported
open Catalog

/- SOURCE: Ketubot 65a:4.
MODELING: Use the literal contrast transmitted from Samuel before any reconciliation. Treat accustomed as a binary category only here. -/

def schedule (p : Person) (cups : Nat) (accustomed : Prop) := p=«shmuel-(amora)» ∧ ((accustomed ∧ cups=1) ∨ (¬accustomed ∧ cups=2))

theorem unexpectedDirection (cups : Nat) : schedule «shmuel-(amora)» cups True → ∀ n : Nat, schedule «shmuel-(amora)» n False → n=cups+1 := by
  unfold schedule at *
  grind

theorem totalIdentifiesMixedPairs (cups : Nat) (accustomed : Prop) : schedule «shmuel-(amora)» cups accustomed → ∀ n : Nat, ∀ a : Prop, schedule «shmuel-(amora)» n a → (cups+n=3 ↔ ¬(accustomed ↔ a)) := by
  unfold schedule at *
  grind

end Talmud.CupsAsReported
