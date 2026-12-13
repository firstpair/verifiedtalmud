import VerifiedTalmud.Catalog

namespace Talmud.AnticipatedLoss
open Catalog

/- SOURCE: Beitzah 27b:9–10.
MODELING: Model the competing readings of Simeon transmitted in Rava’s name for moving an animal that died. Expected marks the prior danger used in the answer. -/

def lenient (p : Person) (sacred : Prop) := p=«shimon-bar-yochai» ∧ ¬sacred

def stricter (p : Person) (sacred : Prop) (expected : Prop) := p=«shimon-bar-yochai» ∧ ¬sacred ∧ expected

theorem sharedInference (sacred : Prop) (expected : Prop) : lenient «shimon-bar-yochai» sacred ∧ stricter «shimon-bar-yochai» sacred expected ↔ ¬sacred ∧ expected := by
  unfold lenient stricter at *
  grind

theorem uninformativeSpecimen (sacred : Prop) (expected : Prop) : ¬(lenient «shimon-bar-yochai» sacred ↔ stricter «shimon-bar-yochai» sacred expected) ↔ ¬sacred ∧ ¬expected := by
  unfold lenient stricter at *
  grind

end Talmud.AnticipatedLoss
