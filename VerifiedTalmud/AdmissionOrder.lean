import VerifiedTalmud.Catalog

namespace Talmud.AdmissionOrder
open Catalog

/- SOURCE: Sanhedrin 30b:15–21.
MODELING: Encode Rav’s four ordered cases before testing the witnesses’ knowledge. Apply Huna son of Rav Yehoshua’s proposed mutual identification in the two-admission case only. The subsequent redundancy objection remains open. -/

def combines (p : Person) (a b : Bool) :=
 p=rav ∧ ((a=true ∧ b=true) ∨ (a=false ∧ b=true))
def informed (p : Person) (first second : Prop) :=
 p=«rav-huna-b-r-yehoshua» ∧ first ∧ second

theorem swap (a b : Bool) : ¬(combines rav a b ↔ combines rav b a) ↔ a≠b := by
  cases a <;> cases b <;> simp [combines]

theorem firstNeeded (x : Prop) : combines rav true true ∧ ¬informed «rav-huna-b-r-yehoshua» x True ↔ ¬x := by
  unfold combines informed at *
  grind

end Talmud.AdmissionOrder
