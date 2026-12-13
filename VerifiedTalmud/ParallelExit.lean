import VerifiedTalmud.Catalog

namespace Talmud.ParallelExit
open Catalog
set_option autoImplicit false

/- A formal correspondence of the two triples of cases, without
   transferring liability between different subjects of the chapter. -/
def pattern (via : Person) (initial laterLong laterShort : Prop) :=
  via = «rebbi-mattaniah» ∧ initial ∧ laterLong ∧ ¬laterShort

def verdict (a b c : Prop) (prior long : Bool) :=
  if prior then a else if long then b else c

theorem agreement (a b c x y z : Prop)
    (one : pattern «rebbi-mattaniah» a b c) (two : pattern «rebbi-mattaniah» x y z)
    (prior long : Bool) : verdict a b c prior long ↔ verdict x y z prior long := by
  unfold pattern at one two
  cases prior <;> cases long <;> simp [verdict] <;> grind

theorem when_length_matters (a b c : Prop) (h : pattern «rebbi-mattaniah» a b c)
    (prior : Bool) :
    verdict a b c prior true ∧ ¬verdict a b c prior false ↔ prior = false := by
  obtain ⟨_,ha,hb,hc⟩ := h
  cases prior <;> simp [verdict,ha,hb,hc]

end Talmud.ParallelExit
