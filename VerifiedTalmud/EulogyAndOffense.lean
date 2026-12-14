import VerifiedTalmud.Catalog

namespace Talmud.EulogyAndOffense
open Catalog

/- SOURCE: Moed Katan 25b:4–6.
MODELING: Distinguish Bar Avin’s objection to imagery from Ashi’s reaction to both speakers. Test whether avoiding the images by itself predicts a favorable reception. Do not assign Ashi a motive or identify the deceased. -/

def first (flame : Prop) (hook : Prop) := flame ∧ hook

def response (p : Person) (offense : Prop) := p=«rav-ashi» ∧ offense

def predict (flame : Prop) (hook : Prop) (offense : Prop) := offense ↔ flame ∨ hook

theorem differentPredictions (flame : Prop) (hook : Prop) (offense : Prop) : first flame hook → response «rav-ashi» offense → predict flame hook offense ∧ ¬predict False False offense := by
  unfold first response predict at *
  grind

theorem missingExplanation (flame : Prop) (hook : Prop) (offense : Prop) : response «rav-ashi» offense → ¬flame → ¬hook → ∀ other : Prop, (offense → flame ∨ hook ∨ other) ↔ other := by
  unfold response at *
  grind

end Talmud.EulogyAndOffense
