import VerifiedTalmud.Catalog

namespace Talmud.WholeClause
open Catalog
set_option autoImplicit false

/- The implication concerning formation is the school's stated premise,
   restricted to the legal classification under discussion. -/
def premise (teacher : Person) (size limb : Prop) :=
  teacher = «rabbi-yose-b-chalafta» ∧ (¬size → ¬limb)

def added (whole size limb : Prop) := whole ∧ ¬(size ∨ limb)

theorem one_reply_suffices (w s l : Prop) (h : premise «rabbi-yose-b-chalafta» s l) :
    added w s l ↔ w ∧ ¬s := by
  unfold premise at h
  unfold added
  grind

theorem other_direction :
    ∃ s l, premise «rabbi-yose-b-chalafta» s l ∧ ¬l ∧ ¬added True s l :=
  ⟨True,False,⟨rfl,fun _ => id⟩,id,fun h => h.2 (.inl trivial)⟩

theorem exact_premise (s l : Prop) :
    premise «rabbi-yose-b-chalafta» s l ↔
      ∀ w : Prop, (w ∧ ¬s) → added w s l := by
  constructor
  · exact fun h w => (one_reply_suffices w s l h).mpr
  · exact fun h => ⟨rfl,fun hs hl => (h True ⟨trivial,hs⟩).2 (.inr hl)⟩

end Talmud.WholeClause
