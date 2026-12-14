import VerifiedTalmud.Catalog

namespace Talmud.CommonCookingBenchmark
open Catalog

/- SOURCE: Shabbat 20a:2.
MODELING: Use a single unspecified benchmark on an ordered scale. Rav requires reaching it in daylight and Yohanan rules out the stated concern once reached. -/

def timely (p : Person) (attained : Nat) (daylight : Nat) := p=rav ∧ attained≤daylight

def laterRule (p : Person) (attained : Nat) (threshold : Nat) (concern : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (attained≤threshold → ¬concern)

theorem consequenceAtALaterCheck (attained : Nat) (threshold : Nat) (daylight : Nat) (concern : Prop) : timely rav attained daylight → daylight≤threshold → laterRule «rabbi-yochanan-b-napacha» attained threshold concern → ¬concern := by
  unfold timely laterRule at *
  grind

theorem lateAttainment (attained : Nat) (threshold : Nat) (daylight : Nat) (concern : Prop) : daylight<attained → attained≤threshold → laterRule «rabbi-yochanan-b-napacha» attained threshold concern → ¬timely rav attained daylight ∧ ¬concern := by
  unfold timely laterRule at *
  grind

end Talmud.CommonCookingBenchmark
