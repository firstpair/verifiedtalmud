import VerifiedTalmud.Catalog

namespace Talmud.UnspecifiedAge
open Catalog

/- SOURCE: Niddah 32a:12–15.
MODELING: Rava distinguishes transmitted age rules from a general supporting verse. Compare a one-day rule and a later threshold, with year lengths unspecified. Model textual reach only. -/

def unspecifiedAge (p : Person) (age : Nat) (years : Nat) := p=rava ∧ (1≤age ∧ age<years+1)

theorem criterion (age : Nat) (years : Nat) : unspecifiedAge rava age years ↔ 0<age ∧ age≤years := by
  unfold unspecifiedAge at *
  grind

theorem consequence (age : Nat) (years : Nat) : unspecifiedAge rava age years ∧ ¬unspecifiedAge rava (age+1) years ↔ age=years ∧ 0<years := by
  unfold unspecifiedAge at *
  grind

end Talmud.UnspecifiedAge
