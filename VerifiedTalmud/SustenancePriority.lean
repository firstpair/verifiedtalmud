import VerifiedTalmud.Catalog

namespace Talmud.SustenancePriority
open Catalog

/- SOURCE: Bava Batra 141a:7.
MODELING: Rabbi Meir and Rabbi Yehuda agree on providing for both but start with opposite cases. Treat a priority as requiring attention to the stronger case whenever the weaker one is met. This compares inferences only, without inferring legal enforceability or a rule for scarcity. -/

def meir (p : Person) (attendSons : Prop) (attendDaughters : Prop) := p=«rabbi-meir» ∧ (attendDaughters → attendSons)

def yehuda (p : Person) (attendSons : Prop) (attendDaughters : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (attendSons → attendDaughters)

theorem agreementUnderUnequalTreatment (attendSons : Prop) (attendDaughters : Prop) : ¬(meir «rabbi-meir» attendSons attendDaughters ↔ yehuda «rabbi-yehudah-b-ilai» attendSons attendDaughters) ↔ (attendSons ∧ ¬attendDaughters) ∨ (attendDaughters ∧ ¬attendSons) := by
  unfold meir yehuda at *
  grind

theorem sharedPracticalConclusion (attendSons : Prop) (attendDaughters : Prop) : (attendDaughters ∧ meir «rabbi-meir» attendSons attendDaughters ↔ attendSons ∧ yehuda «rabbi-yehudah-b-ilai» attendSons attendDaughters) ∧ ((attendSons ∧ yehuda «rabbi-yehudah-b-ilai» attendSons attendDaughters) ↔ attendSons ∧ attendDaughters) := by
  unfold meir yehuda at *
  grind

end Talmud.SustenancePriority
