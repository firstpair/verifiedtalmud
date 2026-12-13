import VerifiedTalmud.Catalog

namespace Talmud.SameDayEligibility
open Catalog

/- SOURCE: Zevachim 12a:11–12.
MODELING: Use the same day ending at an exclusive close. Compare Abbahu's proposed afternoon example with Abaye's allowance for a designation earlier that day. Count noon as arrival of eligibility. -/

def afternoon (p : Person) (designation : Nat) (noon : Nat) (close : Nat) := p=«rabbi-abahu» ∧ noon≤designation ∧ designation<close

def day (p : Person) (designation : Nat) (close : Nat) := p=abaye ∧ designation<close

theorem additionalWitnesses (designation : Nat) (noon : Nat) (close : Nat) : noon<close → (day abaye designation close ∧ ¬afternoon «rabbi-abahu» designation noon close ↔ designation<noon) := by
  unfold afternoon day at *
  grind

theorem transitionAtNoon (designation : Nat) (noon : Nat) (close : Nat) : noon<close → day abaye designation close → ¬afternoon «rabbi-abahu» designation noon close → afternoon «rabbi-abahu» noon noon close ∧ 0<close-noon := by
  unfold afternoon day at *
  grind

end Talmud.SameDayEligibility
