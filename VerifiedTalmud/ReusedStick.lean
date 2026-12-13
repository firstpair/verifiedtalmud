import VerifiedTalmud.Catalog

namespace Talmud.ReusedStick
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:2:5.
MODELING: Count one first use and one further use per subsequent beneficiary of Tarfon’s single stick. No maximum inferred. -/

def story (p : Person) (users : Nat) (reuses : Nat) := p=«rabbi-tarfon» ∧ users=3 ∧ users=1+reuses

theorem reuseConsequence (users : Nat) (reuses : Nat) : story «rabbi-tarfon» users reuses → reuses=2 ∧ 1<users := by
  unfold story at *
  grind

theorem proposedLimit (users : Nat) (reuses : Nat) (limit : Nat) : story «rabbi-tarfon» users reuses → (reuses≤limit ↔ 2≤limit) := by
  unfold story at *
  grind

end Talmud.ReusedStick
