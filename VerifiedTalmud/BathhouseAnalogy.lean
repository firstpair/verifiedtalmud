import VerifiedTalmud.Catalog

namespace Talmud.BathhouseAnalogy
open Catalog

/- SOURCE: Shabbat 151b:2.
MODELING: Rabbi Meir rejects both actions on the floor. Contrast a transfer by immobility with the narrower transfer by resemblance to bare ground. Consider only these actions. -/

def floor (p : Person) (wash : Prop) (oil : Prop) := p=«rabbi-meir» ∧ (wash ∨ oil)

def broad (wash : Prop) (oil : Prop) (immobile : Prop) := (wash ∨ oil) ∧ immobile

def transfer (wash : Prop) (oil : Prop) (confusable : Prop) := (wash ∨ oil) ∧ confusable

theorem exactDifference (wash : Prop) (oil : Prop) (confusable : Prop) (immobile : Prop) : floor «rabbi-meir» wash oil → (broad wash oil immobile ∧ ¬transfer wash oil confusable ↔ immobile ∧ ¬confusable) := by
  unfold floor broad transfer at *
  grind

theorem whichPropertyDecides (wash : Prop) (oil : Prop) : floor «rabbi-meir» wash oil → (broad wash oil True ∧ transfer wash oil True ∧ ¬transfer wash oil False) := by
  unfold floor broad transfer at *
  grind

end Talmud.BathhouseAnalogy
