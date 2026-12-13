import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 1:8:4. Rav's report about creditor handwriting and the inference to another holder, compared with Samuel’s requirement.
MODEL: Represent the inference attributed to the discussion as a constraint, not as an exhaustive rule of Rav.
-/
namespace Talmud.ReceiptCustody
open Catalog

def conforms (v : Person) (own debtor valid : Prop) :=
  if v = «rav» then (¬ debtor → (valid ↔ ¬ own))
  else (valid → own ∧ debtor)

theorem conflict (c d : Prop) :
    (∃ valid, conforms «rav» c d valid ∧ conforms «shmuel-(amora)» c d valid) ↔ c ∨ d := by
  simp [conforms, «rav», «shmuel-(amora)»]
  constructor
  · rintro ⟨v,h⟩; grind
  · intro h; exact ⟨False,by grind⟩

theorem commonApproval (c d : Prop) :
    (conforms «rav» c d True ∧ conforms «shmuel-(amora)» c d True) ↔ c ∧ d := by
  simp [conforms, «rav», «shmuel-(amora)»]; grind

end Talmud.ReceiptCustody
