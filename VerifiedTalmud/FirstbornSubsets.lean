import VerifiedTalmud.Catalog

namespace Talmud.FirstbornSubsets
open Catalog

/- SOURCE: Keritot 4a:12–18.
MODELING: Flags mean explicit source texts retained. Single and pair denote the two classes of attempted derivation separately rebutted in the passage. -/

def single (ox : Prop) (sheep : Prop) (goat : Prop) := (ox ∧ ¬sheep ∧ ¬goat) ∨ (sheep ∧ ¬ox ∧ ¬goat) ∨ (goat ∧ ¬ox ∧ ¬sheep)

def pair (ox : Prop) (sheep : Prop) (goat : Prop) := (ox ∧ sheep ∧ ¬goat) ∨ (ox ∧ goat ∧ ¬sheep) ∨ (sheep ∧ goat ∧ ¬ox)

theorem exhaustion (ox : Prop) (sheep : Prop) (goat : Prop) : ox ∨ sheep ∨ goat → ¬(ox ∧ sheep ∧ goat) → single ox sheep goat ∨ pair ox sheep goat := by
  unfold single pair at *
  grind

theorem complementarity (ox : Prop) (sheep : Prop) (goat : Prop) : single ox sheep goat ↔ pair (¬ox) (¬sheep) (¬goat) := by
  unfold single pair at *
  grind

end Talmud.FirstbornSubsets
