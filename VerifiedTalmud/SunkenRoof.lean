import VerifiedTalmud.Catalog

namespace Talmud.SunkenRoof
open Catalog

/- SOURCE: Bava Batra 7a:1–3.
MODELING: Rav Hama’s objection is subject to the two qualifications in the discussion. Count whole handbreadths to the beams and assume no other grounds for requiring reconstruction. -/

def veto (p : Person) (agreement : Prop) (height : Nat) :=
  p=«rav-hama» ∧ ¬agreement ∧ 10≤height

theorem step (a : Prop) (n : Nat) : (veto «rav-hama» a n ∧ ¬veto «rav-hama» a (n-1)) ↔ ¬a ∧ n=10 := by
  unfold veto; grind

theorem agreement (a : Prop) : (∀ n, ¬veto «rav-hama» a n) ↔ a := by
  unfold veto
  constructor
  · intro h; specialize h 10; grind
  · grind

end Talmud.SunkenRoof
