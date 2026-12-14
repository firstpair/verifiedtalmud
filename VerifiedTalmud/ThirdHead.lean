import VerifiedTalmud.Catalog

namespace Talmud.ThirdHead
open Catalog

/- SOURCE: Keritot 4a:29–31.
MODELING: Model Rami’s challenge to Hisda’s first proposal under a hypothetical additive count for independent heads. No decision on how the third category actually counts. -/

def tally (critic respondent : Person) (a b c n : Nat) := critic=«rami-b-hama» ∧ respondent=«rav-chisda» ∧ a=1 ∧ b=1 ∧ n=a+b+c

theorem matchingTheTwo (fat : Nat) (remnant : Nat) (sacred : Nat) (total : Nat) : tally «rami-b-hama» «rav-chisda» fat remnant sacred total → (total=2 ↔ sacred=0) := by
  unfold tally at *
  grind

theorem requiredOverlap (fat : Nat) (remnant : Nat) (sacred : Nat) (total : Nat) : tally «rami-b-hama» «rav-chisda» fat remnant sacred total → 0<sacred → ∀ d : Nat, total-d=2 → 0<d ∧ d=sacred := by
  unfold tally at *
  grind

end Talmud.ThirdHead
