import VerifiedTalmud.Catalog

namespace Talmud.InkContinuity
open Catalog

/- SOURCE: Shabbat 80a:2–4.
MODELING: Rava distinguishes simultaneous ink quantity from two separate acts where the first quantity no longer remains. Compare the paired half-fig cases only on the need for overlap. Qualifying placement is a separate condition. -/

def combined (p : Person) (left right : Nat) (remains : Bool) (placed : Prop) :=
  p=rava ∧ placed ∧ 2 ≤ (if remains then left else 0) + right

theorem retention (a b : Nat) : (combined rava a b true True ∧ ¬combined rava a b false True) ↔ b<2 ∧ 2≤a+b := by
  simp [combined] <;> omega

theorem halves (r : Bool) (p : Prop) : combined rava 1 1 r p ↔ r=true ∧ p := by
  cases r <;> simp [combined]

end Talmud.InkContinuity
