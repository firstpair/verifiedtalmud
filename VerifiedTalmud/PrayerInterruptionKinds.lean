import VerifiedTalmud.Catalog

namespace Talmud.PrayerInterruptionKinds
open Catalog

/- SOURCE: Berakhot 24b:3–5.
MODELING: Restrict to a single episode. Distinguish spontaneous from voluntary yawning and Zeira's favorable upper sneeze from the lower disturbance. -/

def censure (yawn : Prop) (voluntary : Prop) := yawn ∧ voluntary

def good (p : Person) (upper : Prop) := p=«rav-zera» ∧ upper

def bad (lower : Prop) := lower

def distinct (yawn : Prop) (upper : Prop) (lower : Prop) := ¬(upper ∧ lower) ∧ ¬(yawn ∧ (upper ∨ lower))

theorem noAdverseImplication (yawn : Prop) (voluntary : Prop) (upper : Prop) (lower : Prop) : distinct yawn upper lower → good «rav-zera» upper → ¬bad lower ∧ ¬censure yawn voluntary := by
  unfold censure good bad distinct at *
  grind

theorem unmarkedEpisode (yawn : Prop) (voluntary : Prop) (upper : Prop) (lower : Prop) : upper ∨ lower ∨ yawn → distinct yawn upper lower → (¬good «rav-zera» upper ∧ ¬bad lower ∧ ¬censure yawn voluntary ↔ yawn ∧ ¬voluntary) := by
  unfold censure good bad distinct at *
  grind

end Talmud.PrayerInterruptionKinds
