import VerifiedTalmud.Catalog

namespace Talmud.FoundlingHalf
open Catalog

/- SOURCE: Yoma 85a:3–4.
MODELING: Reish Lakish’s equal-population example. At a fixed even loss the first half is paid, and the second half requires proof. Model payment under both possible evidentiary outcomes. -/

def foundlingHalf (p : Person) (half : Nat) (paid : Nat) (proof : Prop) := p=«rabbi-shimon-b-lakish» ∧ (paid=half ∨ (proof ∧ paid=2*half))

theorem criterion (half : Nat) (paid : Nat) (proof : Prop) (h : foundlingHalf «rabbi-shimon-b-lakish» half paid proof) (e : half<paid) : proof ∧ paid=half*2 := by
  unfold foundlingHalf at *
  grind

theorem consequence (half : Nat) (paid : Nat) (h : 0<half) : foundlingHalf «rabbi-shimon-b-lakish» half paid True ∧ ¬foundlingHalf «rabbi-shimon-b-lakish» half paid False ↔ paid=half*2 := by
  unfold foundlingHalf at *
  grind

end Talmud.FoundlingHalf
