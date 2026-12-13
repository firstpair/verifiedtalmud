import VerifiedTalmud.Catalog

namespace Talmud.LeviteStatements
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:2:4–5.
MODELING: Abun bar Hiyya distinguishes a definite tithe statement from two reports of origin. Restrict the comparison to unmixed claims, using customary giving as a further necessary condition. Do not settle Mana's Sabbatical question. -/

def trusted (p : Person) (definite : Prop) (gift : Prop) (own : Prop) (usual : Prop) := p=«rebbi-abun-b-rebbi-hiyya» ∧ definite ∧ usual ∧ ¬gift ∧ ¬own

def loose (definite : Prop) (gift : Prop) (own : Prop) := definite ∨ gift ∨ own

theorem routineAloneCannotSuffice (definite : Prop) (gift : Prop) (own : Prop) (usual : Prop) : usual → ¬definite → (gift ∨ own) → loose definite gift own ∧ ¬trusted «rebbi-abun-b-rebbi-hiyya» definite gift own usual := by
  unfold trusted loose at *
  grind

theorem whatRefusalReveals (definite : Prop) (gift : Prop) (own : Prop) (usual : Prop) : definite → ¬gift → ¬own → (¬trusted «rebbi-abun-b-rebbi-hiyya» definite gift own usual ↔ ¬usual) := by
  unfold trusted at *
  grind

end Talmud.LeviteStatements
