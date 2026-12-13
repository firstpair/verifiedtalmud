import VerifiedTalmud.Catalog

namespace Talmud.CookingAndAttribution
open Catalog

/- SOURCE: Chullin 15a:10–11.
MODELING: Use the recited teaching and the proposed attribution to Meir. As a hypothetical conflict test assume an added denial of permission at the time in question. This is not an attribution of an absolute prohibition to Yehuda. -/

def recital (p : Person) (intentional : Prop) (allowed : Prop) := p=«rabbi-meir» ∧ (allowed ↔ ¬intentional)

def conflict (allowed : Prop) (judah : Prop) := judah → ¬allowed

theorem whenSilencingNeedsExplanation (intentional : Prop) (allowed : Prop) (judah : Prop) : recital «rabbi-meir» intentional allowed → judah → (¬conflict allowed judah ↔ ¬intentional) := by
  unfold recital conflict at *
  grind

theorem whatAgreementCannotShow (judah : Prop) : judah → recital «rabbi-meir» True False ∧ conflict False judah ∧ recital «rabbi-meir» False True ∧ ¬conflict True judah := by
  unfold recital conflict at *
  grind

end Talmud.CookingAndAttribution
