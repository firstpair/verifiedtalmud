import VerifiedTalmud.Catalog

namespace Talmud.CourtyardGrammar
open Catalog

/- SOURCE: Bava Metzia 102a:16–17.
MODELING: Distinguish the location of refuse from the status of the shed under the lease. Limit to sheds within the yard. -/

def nested (p : Person) (inYard : Prop) (inShed : Prop) := p=abaye ∧ inYard ∧ inShed

def separate (inYard : Prop) (inShed : Prop) := inYard ∨ inShed

def lease (p : Person) (leased : Prop) (bare : Prop) := p=«rav-ashi» ∧ (bare → ¬leased)

theorem differenceInCoverage (inYard : Prop) (inShed : Prop) : inYard → (separate inYard inShed ∧ ¬nested abaye inYard inShed ↔ ¬inShed) := by
  unfold nested separate at *
  grind

theorem limitOfTheInference (inYard : Prop) (inShed : Prop) (leased : Prop) (bare : Prop) : nested abaye inYard inShed → lease «rav-ashi» leased bare → leased → ¬bare ∧ inShed := by
  unfold nested lease at *
  grind

end Talmud.CourtyardGrammar
