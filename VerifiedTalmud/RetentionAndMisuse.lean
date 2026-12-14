import VerifiedTalmud.Catalog

namespace Talmud.RetentionAndMisuse
open Catalog

/- SOURCE: Zevachim 85b:2–3.
MODELING: For the specified lesser offerings encode Yohanan’s prerequisite for misuse and the resolution retaining the portions. Applied denotes the prerequisite blood rite. -/

def position (p : Person) (applied : Prop) (misuse : Prop) (retained : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (misuse → applied) ∧ retained

theorem counterexample (applied : Prop) (misuse : Prop) (retained : Prop) : position «rabbi-yochanan-b-napacha» applied misuse retained → ¬applied → ¬(retained → misuse) := by
  unfold position at *
  grind

theorem limitsAfterFulfillment  : position «rabbi-yochanan-b-napacha» True True True ∧ position «rabbi-yochanan-b-napacha» True False True := by
  unfold position at *
  grind

end Talmud.RetentionAndMisuse
