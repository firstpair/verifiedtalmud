import VerifiedTalmud.Catalog

namespace Talmud.DateOrSpacing
open Catalog

/- SOURCE: Gittin 87a:12–14.
MODELING: For documents above the signature-adjacent one compare Meir’s separation ground with a space-only test, keeping the wording fixed. -/

def dateBarrier (p : Person) (sharedDate : Prop) := p=«rabbi-meir» ∧ ¬sharedDate

def gapBarrier (spaced : Prop) := spaced

theorem discriminatingCase (spaced : Prop) (sharedDate : Prop) : ¬sharedDate → (¬(dateBarrier «rabbi-meir» sharedDate ↔ gapBarrier spaced) ↔ ¬spaced) := by
  unfold dateBarrier gapBarrier at *
  grind

theorem inference (spaced : Prop) (sharedDate : Prop) : (dateBarrier «rabbi-meir» sharedDate ∨ gapBarrier spaced) → ¬spaced → ¬sharedDate ∧ dateBarrier «rabbi-meir» sharedDate := by
  unfold dateBarrier gapBarrier at *
  grind

end Talmud.DateOrSpacing
