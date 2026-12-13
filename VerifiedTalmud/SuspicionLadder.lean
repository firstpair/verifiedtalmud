import VerifiedTalmud.Catalog

namespace Talmud.SuspicionLadder
open Catalog

/- SOURCE: Moed Katan 18b:16–17.
MODELING: The initial maxim with the provocation exception. Its transmission through Rav has an alternative baraita version. These are premises under discussion, never a method of judging actual accusations. -/

def fits (author : Person) (charge provoke done part thought pleased : Prop) :=
  author = «rabbi-reuven-b-itztrobeli» ∧
  (charge → provoke ∨ done ∨ part ∨ thought ∨ pleased)

theorem lastBranch (c p d a t w : Prop)
    (h : fits «rabbi-reuven-b-itztrobeli» c p d a t w)
    (hc : c) (he : ¬(d ∨ a ∨ t)) : ¬p → w := by
  unfold fits at h
  grind

theorem limit (p w : Prop) :
    fits «rabbi-reuven-b-itztrobeli» True p False False False w ↔ p ∨ w := by
  simp [fits]

end Talmud.SuspicionLadder
