import VerifiedTalmud.Catalog

namespace Talmud.OathThenPayment
open Catalog

/- SOURCE: Bava Kamma 108b:1–2.
MODELING: Owner means payment goes to the depositor rather than the bailee. Compare the opening inference for a sworn bailee with Rava's reading based on subsequent payment. -/

def opening (sworn : Prop) (owner : Prop) := sworn → owner

def latter (p : Person) (sworn : Prop) (paid : Prop) (owner : Prop) := p=rava ∧ (sworn → (owner ↔ ¬paid))

theorem forcedConflict (sworn : Prop) (paid : Prop) (owner : Prop) : sworn → paid → ¬(opening sworn owner ∧ latter rava sworn paid owner) := by
  unfold opening latter at *
  grind

theorem agreementBeforePayment (sworn : Prop) (paid : Prop) (owner : Prop) : sworn → ¬paid → (opening sworn owner ∧ latter rava sworn paid owner ↔ owner) := by
  unfold opening latter at *
  grind

end Talmud.OathThenPayment
