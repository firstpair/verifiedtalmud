import VerifiedTalmud.Catalog

namespace Talmud.OpponentPremise
open Catalog

/- SOURCE: Menachot 82b:3–5.
MODELING: Possible denotes allowing inference from an impossible alternative to a possible one. Distinguish Akiva's own premise from his conditional objection to Eliezer. -/

def position (p : Person) (possible : Prop) := p=Person.akiva ∧ ¬possible

def requirements (possible : Prop) (parallel : Prop) (derive : Prop) := derive → possible ∧ parallel

def distinction (parallel : Prop) := ¬parallel

theorem independentObjection (parallel : Prop) (derive : Prop) : distinction parallel → requirements True parallel derive → ¬derive := by
  unfold requirements distinction at *
  grind

theorem noRetractionRequired (possible : Prop) (derive : Prop) : position Person.akiva possible → requirements possible True derive → ¬derive := by
  unfold position requirements at *
  grind

end Talmud.OpponentPremise
