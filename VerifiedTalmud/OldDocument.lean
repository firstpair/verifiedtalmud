import VerifiedTalmud.Catalog

namespace Talmud.OldDocument
open Catalog

/- SOURCE: Gittin 79b:9–13.
MODELING: Two reports of Shmuel distinguish preserving a subsequent marriage from permission to marry after receipt. Hold the original document defect fixed. -/

def oldDocument (p : Person) (married : Prop) (broader : Prop) (received : Prop) := p=«shmuel-(amora)» ∧ (received ∧ (married ∨ broader))

theorem criterion (married : Prop) (received : Prop) : oldDocument «shmuel-(amora)» married True received ∧ ¬oldDocument «shmuel-(amora)» married False received ↔ received ∧ ¬married := by
  unfold oldDocument at *
  grind

theorem consequence (married : Prop) (received : Prop) : oldDocument «shmuel-(amora)» married True received ∧ oldDocument «shmuel-(amora)» married False received ↔ married ∧ received := by
  unfold oldDocument at *
  grind

end Talmud.OldDocument
