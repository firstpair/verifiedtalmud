import VerifiedTalmud.Catalog

namespace Talmud.PhraseAllocation
open Catalog

/- SOURCE: Temurah 7a:2–3.
MODELING: Treat the disputed phrase as assigned to exactly one operation. Elsewhere means a separate expression already teaches sprinkling. Test the objection to redundancy. -/

def yose (p : Person) (collection : Prop) (sprinkling : Prop) := p=«rabbi-yose-b-yehudah» ∧ collection ∧ ¬sprinkling

def first (collection : Prop) (sprinkling : Prop) := sprinkling ∧ ¬collection

def unique (sprinkling : Prop) (elsewhere : Prop) := sprinkling → ¬elsewhere

theorem allocationForced (collection : Prop) (sprinkling : Prop) (elsewhere : Prop) : (yose «rabbi-yose-b-yehudah» collection sprinkling ∨ first collection sprinkling) → elsewhere → unique sprinkling elsewhere → yose «rabbi-yose-b-yehudah» collection sprinkling := by
  unfold yose first unique at *
  grind

theorem whatTheReplyChanges (collection : Prop) (sprinkling : Prop) (elsewhere : Prop) : first collection sprinkling → (unique sprinkling elsewhere ↔ ¬elsewhere) := by
  unfold first unique at *
  grind

end Talmud.PhraseAllocation
