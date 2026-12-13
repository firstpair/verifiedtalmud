import VerifiedTalmud.Catalog

namespace Talmud.CreditorHand
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 7:7:9.
MODELING: Keep the same document in the creditor’s handwriting. Compare the inference from Rav permitting it with a third party to Samuel’s necessary conditions. This tests the contrast before the final suggestion about a testamentary gift. -/

def passes (p : Person) (creditorHolds debtorWrote : Prop) :=
  (p = rav ∧ ¬creditorHolds) ∨
  (p = «shmuel-(amora)» ∧ creditorHolds ∧ debtorWrote)

theorem conflict (c : Prop) :
    (passes rav c False ∧ ¬passes «shmuel-(amora)» c False) ↔ ¬c := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold passes
  grind

theorem transfer (c : Prop) :
    (passes rav c False ↔ ¬passes rav (¬c) False) ∧
    (passes «shmuel-(amora)» c False ↔ passes «shmuel-(amora)» (¬c) False) := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold passes
  grind

end Talmud.CreditorHand
