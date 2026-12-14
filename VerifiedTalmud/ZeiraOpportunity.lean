import VerifiedTalmud.Catalog

namespace Talmud.ZeiraOpportunity
open Catalog

/- SOURCE: Yoma 87a:15.
MODELING: Separate Zeira’s making himself available from an actual response. Assume that an immediate voluntary response requires access and willingness. Do not assert either suffices. -/

def visit (p : Person) (accessible : Prop) := p=«rav-zera» ∧ accessible

def requiresBoth (accessible : Prop) (willing : Prop) (reply : Prop) := reply → accessible ∧ willing

theorem noAutomaticApology (accessible : Prop) (willing : Prop) : visit «rav-zera» accessible → willing → requiresBoth accessible willing False ∧ requiresBoth accessible willing True := by
  unfold visit requiresBoth at *
  grind

theorem whatAccessRemoves (accessible : Prop) (willing : Prop) (reply : Prop) : visit «rav-zera» accessible → (requiresBoth accessible willing reply ↔ (reply → willing)) := by
  unfold visit requiresBoth at *
  grind

end Talmud.ZeiraOpportunity
