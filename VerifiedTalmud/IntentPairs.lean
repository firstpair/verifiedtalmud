import VerifiedTalmud.Catalog

namespace Talmud.IntentPairs
open Catalog

/- SOURCE: Menachot 17a:3–5.
MODELING: Limit the question to which target intentions can produce the disputed status during the burning service. Keep the initial proposed analogy distinct from Hisda's reported restriction. -/

def analogy (eating : Prop) (burning : Prop) := eating ∨ burning

def restricted (p : Person) (eating : Prop) := p=«rav-chisda» ∧ eating

theorem differentVerdict (eating : Prop) (burning : Prop) : analogy eating burning ∧ ¬restricted «rav-chisda» eating ↔ burning ∧ ¬eating := by
  unfold analogy restricted at *
  grind

theorem bothIntentions (eating : Prop) : eating → ∀ b : Prop, analogy eating b ∧ restricted «rav-chisda» eating := by
  unfold analogy restricted at *
  grind

end Talmud.IntentPairs
