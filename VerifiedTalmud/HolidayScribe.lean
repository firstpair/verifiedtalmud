import VerifiedTalmud.Catalog

namespace Talmud.HolidayScribe
open Catalog

/- SOURCE: Jerusalem Moed Katan 3:4:1,3–5.
MODELING: Hold the disputed loan circumstances separate. Compare
the inferred self-only restriction on writing and spinning with
Rav’s reading of the restriction as applying to stock. -/

def document (reader : Person) (distrust scribeNeeds : Prop) :=
  reader = «rabbi-yirmeyah» ∧ (distrust ∨ scribeNeeds)

theorem competingCases (past scribe nextLoan : Prop) :
    (document «rabbi-yirmeyah» past scribe ↔ (past ∨ nextLoan)) ↔
      (¬ past → (scribe ↔ nextLoan)) := by
  unfold document
  grind

theorem professionalObjection (past nextLoan : Prop) :
    (∃ s, document «rabbi-yirmeyah» past s ∧ ¬ (past ∨ nextLoan)) ↔
      ¬ past ∧ ¬ nextLoan := by
  constructor
  · rintro ⟨_,_,h⟩
    exact ⟨fun p => h (.inl p),fun n => h (.inr n)⟩
  · rintro ⟨p,n⟩
    exact ⟨True,⟨rfl,.inr trivial⟩,fun h => h.elim p n⟩

def immediate (teacher : Person) (forSelf stock : Prop) :=
  teacher = rav ∧ (forSelf ∨ ¬ stock)

theorem practicalDifference (own stock : Prop) :
    (immediate rav own stock ∧ ¬ own) ↔ ¬ own ∧ ¬ stock := by
  unfold immediate
  grind

theorem noRecipientRule :
    ¬ ∃ byRecipient : Prop → Prop, ∀ own stock : Prop,
      byRecipient own ↔ immediate rav own stock := by
  rintro ⟨_,h⟩
  have a := (h False False).mpr ⟨rfl,.inr id⟩
  exact ((h False True).mp a).2.elim id (fun n => n trivial)

end Talmud.HolidayScribe
