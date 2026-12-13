import VerifiedTalmud.Catalog

namespace Talmud.PaddaInterval
open Catalog

/- SOURCE: Nedarim 29b:3–5.
MODELING: Use Pappa’s possible defense of Bar Padda. Model passage of time alone, assuming no redemption. Count completed days from the declaration. -/

def later (r p : Person) (initial : Prop) (n : Nat) := r=«rav-pappa» ∧ p=«bar-padda» ∧ ¬initial ∧ 30≤n

theorem gap (n : Nat) : later «rav-pappa» «bar-padda» False n ∧ ¬later «rav-pappa» «bar-padda» True n ↔ 30≤n := by
  unfold later at *
  grind

theorem transition (i : Prop) (n : Nat) : ¬later «rav-pappa» «bar-padda» i n ∧ later «rav-pappa» «bar-padda» i (n+1) ↔ n=29 ∧ ¬i := by
  unfold later at *
  grind

end Talmud.PaddaInterval
