import VerifiedTalmud.Catalog

namespace Talmud.CreditorDemand
open Catalog

/- SOURCE: Shevuot 41a:9–11.
MODELING: Compare the request-dependent oath with the court acting on a diminished note. Apply the final scholar qualification to the ordinary request branch only. -/

def ordinary (p : Person) (requested : Prop) (scholar : Prop) := p=«rav-pappa» ∧ requested ∧ ¬scholar

def court (p : Person) (vitiated : Prop) := p=«rav-ashi» ∧ vitiated

theorem noRequest (requested : Prop) (vitiated : Prop) (scholar : Prop) : ¬requested → (¬(ordinary «rav-pappa» requested scholar ↔ court «rav-ashi» vitiated) ↔ vitiated) := by
  unfold ordinary court at *
  grind

theorem ordinaryClaimant (requested : Prop) (vitiated : Prop) (scholar : Prop) : ¬vitiated → ¬scholar → (ordinary «rav-pappa» requested scholar ∨ court «rav-ashi» vitiated ↔ requested) := by
  unfold ordinary court at *
  grind

end Talmud.CreditorDemand
