import VerifiedTalmud.Catalog

namespace Talmud.TitheAcquisition
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 1:2:5.
MODELING: Test Yose’s withdrawn designation argument against Eleazar’s failure of acquisition, assuming designation through this purchase requires acquisition. -/

def refusal (p : Person) (acquired : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬acquired

def old (offering : Prop) (trigger : Prop) := trigger → offering

def bridge (acquired : Prop) (offering : Prop) := offering → acquired

theorem withdrawal (acquired : Prop) (offering : Prop) (trigger : Prop) : refusal «rabbi-elazar-b-pedat» acquired → trigger → ¬(old offering trigger ∧ bridge acquired offering) := by
  unfold refusal old bridge at *
  grind

theorem sourceOfTension (acquired : Prop) (offering : Prop) (trigger : Prop) : refusal «rabbi-elazar-b-pedat» acquired → (old offering trigger ∧ bridge acquired offering ↔ ¬trigger ∧ ¬offering) := by
  unfold refusal old bridge at *
  grind

end Talmud.TitheAcquisition
