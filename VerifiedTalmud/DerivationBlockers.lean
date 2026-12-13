import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 17a:6-9. Rabba asks why all three disqualifications are specified. The first two share exclusion from teruma, unlike the third.
MODEL: Record the teruma barrier to deriving the pending-atonement case from source cases. A source may be impure, immersed that day, or awaiting atonement. Only evaluate this objection.
-/
namespace Talmud.DerivationBlockers
open Catalog

def test (v : Person) (impure immersed pending : Nat) := v=«rabbah-b-nachmani» ∧ 0<impure+immersed ∧ pending=0

theorem combine (a b c d e f : Nat) (h : test «rabbah-b-nachmani» a b c) :
    test «rabbah-b-nachmani» (a+d) (b+e) (c+f) ↔ f=0 := by
  simp [test] at * <;> omega

theorem recover (a b c d e f : Nat) (h : test «rabbah-b-nachmani» (a+d) (b+e) (c+f)) (p : 0<a+b) (q : 0<d+e) :
    test «rabbah-b-nachmani» a b c ∧ test «rabbah-b-nachmani» d e f := by
  simp [test] at * <;> omega

end Talmud.DerivationBlockers
