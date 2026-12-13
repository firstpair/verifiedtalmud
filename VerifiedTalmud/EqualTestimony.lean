import VerifiedTalmud.Catalog

namespace Talmud.EqualTestimony
open Catalog

/- SOURCE: Ketubot 20a:2–4.
MODELING: Ashi distinguishes ancestral possession in the Bar Shatya example. Model only the route of maintaining prior title by offsetting contradictory pairs. The alternative without ancestral proof is not a positive finding of title. -/

def preserve (p : Person) (ancestral : Prop) (pro : Nat) (con : Nat) := p=«rav-ashi» ∧ (ancestral ∧ pro=2 ∧ con=2)

theorem criterion (ancestral : Prop) (pro : Nat) (con : Nat) (h : pro=2 ∧ con=2) : preserve «rav-ashi» ancestral pro con ↔ ancestral := by
  unfold preserve at *
  grind

theorem consequence (ancestral : Prop) (pro : Nat) (con : Nat) (h : pro+con=4) : preserve «rav-ashi» ancestral pro con ↔ ancestral ∧ pro=con := by
  unfold preserve at *
  grind

end Talmud.EqualTestimony
