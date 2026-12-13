import VerifiedTalmud.Catalog

namespace Talmud.LaterOfferings
open Catalog
set_option autoImplicit false

def credited (p : Person) (laterCount : Nat) :=
  p = «shimon-bar-yochai» ∧ laterCount = 2

def bridge (shavingValid : Prop) (laterCount : Nat) :=
  ¬shavingValid → laterCount = 0

theorem inference (ok : Prop) (n : Nat)
    (a : credited «shimon-bar-yochai» n) (h : bridge ok n) : ok := by
  unfold credited at a
  unfold bridge at h
  grind

theorem missing_bridge :
    ∃ ok : Prop, ∃ n : Nat, credited «shimon-bar-yochai» n ∧ ¬ok ∧ ¬bridge ok n := by
  refine ⟨False,2,⟨rfl,rfl⟩,id,?_⟩
  simp [bridge]

end Talmud.LaterOfferings
