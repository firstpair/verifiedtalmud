import VerifiedTalmud.Catalog

namespace Talmud.PurityCounterexampleScope
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 1:1:6.
MODELING: Model Hisda's challenge with ordinary sacrificial food absent. Compare extension to the stricter purification water setting. Counter marks a relevant case. -/

def challenge (p : Person) (sacred : Prop) (counter : Prop) := p=«rav-chisda» ∧ counter ∧ ¬sacred

def narrow (sacred : Prop) (counter : Prop) := counter → sacred

def expanded (sacred : Prop) (water : Prop) (counter : Prop) := counter → sacred ∨ water

theorem discrimination (sacred : Prop) (counter : Prop) : challenge «rav-chisda» sacred counter → ¬narrow sacred counter := by
  unfold challenge narrow at *
  grind

theorem whatTheAnswerRequires (sacred : Prop) (water : Prop) (counter : Prop) : challenge «rav-chisda» sacred counter → (expanded sacred water counter ↔ water) := by
  unfold challenge expanded at *
  grind

end Talmud.PurityCounterexampleScope
