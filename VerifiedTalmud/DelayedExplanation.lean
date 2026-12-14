import VerifiedTalmud.Catalog

namespace Talmud.DelayedExplanation
open Catalog

/- SOURCE: Gittin 89b:3–4.
MODELING: Compare Rabba bar Rav Huna’s express ten-day allowance, inclusive, with the possibility reading challenged by Pappa. Test only the stated grounds for setting aside the rumor. -/

def express (p : Person) (elapsed : Nat) (stated : Prop) := p=«rabbah-b-rav-huna» ∧ stated ∧ elapsed≤10

def possible (plausible : Prop) := plausible

theorem residualControversy (elapsed : Nat) (stated : Prop) (plausible : Prop) : elapsed≤10 → (stated → plausible) → (¬(express «rabbah-b-rav-huna» elapsed stated ↔ possible plausible) ↔ ¬stated ∧ plausible) := by
  unfold express possible at *
  grind

theorem windowExhaustion (elapsed : Nat) (delay : Nat) (stated : Prop) : express «rabbah-b-rav-huna» elapsed stated → (¬express «rabbah-b-rav-huna» (elapsed+delay) stated ↔ 10-elapsed<delay) := by
  unfold express at *
  grind

end Talmud.DelayedExplanation
