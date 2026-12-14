import VerifiedTalmud.Catalog

namespace Talmud.GreetingPriority
open Catalog

/- SOURCE: Berakhot 6b:37.
MODELING: Consider meetings where both greet. Use Huna’s precedence rule for one known to receive habitual greetings, leaving nonresponse outside the comparison. -/

def precedence (p : Person) (selfTime : Nat) (otherTime : Nat) (known : Prop) := p=«rav-huna» ∧ (known → selfTime<otherTime)

theorem mutualAnticipation (selfTime : Nat) (otherTime : Nat) (known : Prop) : known → precedence «rav-huna» selfTime otherTime known → ¬precedence «rav-huna» otherTime selfTime known := by
  unfold precedence at *
  grind

theorem delay (selfTime : Nat) (otherTime : Nat) (known : Prop) : known → precedence «rav-huna» selfTime otherTime known → ∀ n : Nat, precedence «rav-huna» (selfTime+n) otherTime known ↔ n<otherTime-selfTime := by
  unfold precedence at *
  grind

end Talmud.GreetingPriority
