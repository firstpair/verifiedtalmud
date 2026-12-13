import VerifiedTalmud.Catalog

namespace Talmud.ElderRetroactivity
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:4:3.
MODELING: For an initial obstacle removed later compare retrospective dissolution with prospective cure, using the first teaching only. Ignore dispute about subsequent marriage. -/

def elder (original : Nat) (check : Nat) := original≤check

def doctor (visit : Nat) (check : Nat) := visit≤check

theorem exposure (original : Nat) (visit : Nat) (check : Nat) : original≤visit → (¬(elder original check ↔ doctor visit check) ↔ original≤check ∧ check<visit) := by
  unfold elder doctor at *
  grind

theorem originalMoment (original : Nat) (visit : Nat) : original≤visit → (elder original original ∧ doctor visit original ↔ original=visit) := by
  unfold elder doctor at *
  grind

end Talmud.ElderRetroactivity
