import VerifiedTalmud.Catalog

namespace Talmud.PrayerBeforeTrouble
open Catalog

/- SOURCE: Sanhedrin 44b:7.
MODELING: Project Rabbi Elazar's counterfactual about Abraham onto an ordered timeline. Lack of earlier prayer implies no survivor in this example. Do not reverse it into a guarantee. -/

def claim (p : Person) (prayer : Nat) (trouble : Nat) (survives : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬(prayer<trouble) → ¬survives)

theorem strictPriority (prayer : Nat) (trouble : Nat) (survives : Prop) : claim «rabbi-elazar-b-pedat» prayer trouble survives → survives → prayer+1≤trouble := by
  unfold claim at *
  grind

theorem insufficientGuarantee (prayer : Nat) (trouble : Nat) : claim «rabbi-elazar-b-pedat» prayer trouble True ∧ claim «rabbi-elazar-b-pedat» prayer trouble False ↔ prayer<trouble := by
  unfold claim at *
  grind

end Talmud.PrayerBeforeTrouble
