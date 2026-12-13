import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 17a:11. Rabbi distinguishes valuing a wealthy man from matching his existing undertaking.
MODEL: Fix the wealthy subject and poor speaker. Compare a priest's reduced assessment with the full fixed valuation.
-/
namespace Talmud.EchoedValuation
open Catalog

def due (v : Person) (repeatVow : Bool) (reduced full : Nat) :=
  if v=«rabi» ∧ repeatVow then full else reduced

theorem excess (p f : Nat) (h : p≤f) :
    due «rabi» true p f = due «rabi» false p f + (f-p) := by
  simp [due]; omega

theorem identified (p f : Nat) (h : p<f) (b : Bool) :
    due «rabi» b p f > p ↔ b=true := by
  cases b <;> simp [due,h]

end Talmud.EchoedValuation
