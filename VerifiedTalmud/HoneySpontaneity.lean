import VerifiedTalmud.Catalog

namespace Talmud.HoneySpontaneity
open Catalog

/- SOURCE: Shabbat 19b:1.
MODELING: Model the two rulings in the precedent cited by the amora Elazar. The person key denotes the transmitter, not his tannaitic namesake. -/

def citation (p : Person) (crushed : Prop) (spontaneous : Prop) (permit : Prop) := p=«rabbi-elazar-b-pedat» ∧ (crushed ∧ spontaneous → permit)

def baseline (crushed : Prop) (spontaneous : Prop) (permit : Prop) := crushed ∧ spontaneous → ¬permit

theorem scopeOfDisagreement (crushed : Prop) (spontaneous : Prop) (permit : Prop) : ¬(citation «rabbi-elazar-b-pedat» crushed spontaneous permit ↔ baseline crushed spontaneous permit) ↔ crushed ∧ spontaneous := by
  unfold citation baseline at *
  grind

theorem noExtrapolation (crushed : Prop) (spontaneous : Prop) : ¬crushed → ∀ b : Prop, citation «rabbi-elazar-b-pedat» crushed spontaneous b ∧ baseline crushed spontaneous b := by
  unfold citation baseline at *
  grind

end Talmud.HoneySpontaneity
