import VerifiedTalmud.Catalog

namespace Talmud.OneForOneLimit
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:3:5.
MODELING: Use Yohanan's contrast to test the stated one-for-one example as one unit separated per one remaining unit. The compressed ratio may be read differently. Only the non-discharge branch is modeled. -/

def equalParts (p : Person) (gift : Nat) (remainder : Nat) (total : Nat) (intent : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬intent ∧ gift=remainder ∧ gift+remainder=total

theorem parityRequirement (gift : Nat) (remainder : Nat) (total : Nat) (intent : Prop) : equalParts «rabbi-yochanan-b-napacha» gift remainder total intent → total=2*gift ∧ ¬∃ k : Nat, total=2*k+1 := by
  unfold equalParts at *
  grind

theorem uniqueDivision (gift : Nat) (remainder : Nat) (total : Nat) (intent : Prop) : equalParts «rabbi-yochanan-b-napacha» gift remainder total intent → ∀ g r : Nat, equalParts «rabbi-yochanan-b-napacha» g r total intent → g=gift ∧ r=remainder := by
  unfold equalParts at *
  grind

end Talmud.OneForOneLimit
