import VerifiedTalmud.Catalog

namespace Talmud.MeritDelay
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:5:1.
MODELING: Model only the internal logic of Simeon’s objection. A quiet initial result is compatible with innocence or, under Rabbi, with guilt and a delaying merit. No historical or empirical conclusion follows. -/

def quiet (p : Person) (innocent merit : Prop) :=
  innocent ∨ (p=rabi ∧ merit)

theorem ambiguity (m : Prop) : (quiet rabi True m ∧ quiet rabi False m ∧ ¬quiet «shimon-bar-yochai» False m) ↔ m := by
  have h : «shimon-bar-yochai» ≠ rabi := by decide
  unfold quiet
  grind

theorem common (i m : Prop) : (quiet «shimon-bar-yochai» i m ∧ quiet rabi i m) ↔ i := by
  have h : «shimon-bar-yochai» ≠ rabi := by decide
  unfold quiet
  grind

end Talmud.MeritDelay
