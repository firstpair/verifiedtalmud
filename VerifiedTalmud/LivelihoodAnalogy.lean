import VerifiedTalmud.Catalog

namespace Talmud.LivelihoodAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:11:9.
MODELING: Reconstruct the comparison reported from Meir. Service states the comparison premise. Sin is treated as an explicit defeater, not as an empirical diagnosis. -/

def comparison (p : Person) (animal : Prop) (service : Prop) (sin : Prop) (easy : Prop) := p=«rabbi-meir» ∧ (animal ∧ service ∧ ¬sin → easy)

theorem defeaterRequired (animal : Prop) (service : Prop) (sin : Prop) (easy : Prop) : comparison «rabbi-meir» animal service sin easy → animal → service → ¬easy → sin := by
  unfold comparison at *
  grind

theorem premiseDiagnosis (animal : Prop) (service : Prop) (sin : Prop) (easy : Prop) : ¬sin → ¬easy → (comparison «rabbi-meir» animal service sin easy ↔ ¬animal ∨ ¬service) := by
  unfold comparison at *
  grind

end Talmud.LivelihoodAnalogy
