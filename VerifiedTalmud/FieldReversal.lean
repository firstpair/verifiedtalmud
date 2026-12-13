import VerifiedTalmud.Catalog

namespace Talmud.FieldReversal
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:4:2–3.
MODELING: After a judicial transfer, distinguish rebuttal of the previous possession evidence from affirmative proof of title. Model Nahman bar Jacob’s reversal and Rav’s burden after transfer. Reuben and Simeon are hypothetical litigants. -/

def returnField (p : Person) (rebut title : Prop) :=
  title ∨ (p=«rav-nachman-b-yaakov» ∧ rebut)

theorem contrast (r t : Prop) :
    (returnField «rav-nachman-b-yaakov» r t ∧ ¬returnField rav r t) ↔ r ∧ ¬t := by
  have ne : rav ≠ «rav-nachman-b-yaakov» := by decide
  unfold returnField
  grind

theorem common (r t : Prop) :
    (returnField «rav-nachman-b-yaakov» r t ∧ returnField rav r t) ↔ t := by
  have ne : rav ≠ «rav-nachman-b-yaakov» := by decide
  unfold returnField
  grind

theorem robust (t : Prop) :
    (∀ r, returnField «rav-nachman-b-yaakov» r t ↔ returnField rav r t) ↔ t := by
  have ne : rav ≠ «rav-nachman-b-yaakov» := by decide
  constructor
  · intro h
    have x := h True
    unfold returnField at *
    grind
  · unfold returnField
    grind

end Talmud.FieldReversal
