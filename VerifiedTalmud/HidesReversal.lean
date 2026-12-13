import VerifiedTalmud.Catalog

namespace Talmud.HidesReversal
open Catalog
set_option autoImplicit false

/- Interpretations concern susceptibility by intention. No
   conclusion about acquisition by despair alone is built in. -/
def counts (second : Person) (thefts robberies a b : Nat) :=
  second = «shimon-bar-yochai» ∧ a = thefts ∧ b = robberies

theorem tie (t r a b : Nat) (h : counts «shimon-bar-yochai» t r a b) :
    (a = b ↔ t = r) ∧ (a+b = t+r) := by
  obtain ⟨_,rfl,rfl⟩ := h
  simp

theorem restore (total first : Nat) :
    (∃ t r, t+r = total ∧ counts «shimon-bar-yochai» t r first (total-first))
    ↔ first ≤ total := by
  constructor
  · rintro ⟨t,r,eq,_,a,_⟩
    omega
  · intro h
    exact ⟨first,total-first,by omega,rfl,rfl,rfl⟩

def objection (speaker : Person) (needsTrim thought : Prop) :=
  speaker = «rabbah-b-rav-chanan» ∧ ¬needsTrim ∧ thought

theorem exception_case (n t : Prop) (h : objection «rabbah-b-rav-chanan» n t) :
    ¬(t → n) ∧ ¬(t ↔ n) := by
  unfold objection at h
  grind

end Talmud.HidesReversal
