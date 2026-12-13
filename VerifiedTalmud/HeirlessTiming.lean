import VerifiedTalmud.Catalog

namespace Talmud.HeirlessTiming
open Catalog
set_option autoImplicit false

/- An opportunity at a transition, without assuming an effective transfer. -/
def overlap (owner visitor : Person) (start finish death : Nat) :=
  owner = «rabbi-yehudah-hinduah» ∧ visitor = «mar-zutra» ∧ start ≤ death ∧ death ≤ finish

theorem unknown_time (a b lo hi : Nat) (h : lo ≤ hi) :
    (∀ t, lo ≤ t → t ≤ hi → overlap «rabbi-yehudah-hinduah» «mar-zutra» a b t) ↔
    a ≤ lo ∧ hi ≤ b := by
  constructor
  · intro f
    exact ⟨(f lo (Nat.le_refl _) h).2.2.1,(f hi h (Nat.le_refl _)).2.2.2⟩
  · intro g t x y
    exact ⟨rfl,rfl,by omega,by omega⟩

theorem possible (a b lo hi : Nat) (h : lo ≤ hi) (g : a ≤ b) :
    (∃ t, lo ≤ t ∧ t ≤ hi ∧ overlap «rabbi-yehudah-hinduah» «mar-zutra» a b t) ↔
    a ≤ hi ∧ lo ≤ b := by
  simp only [overlap,true_and]
  constructor
  · rintro ⟨t,x,y,z⟩
    omega
  · intro x
    exact ⟨max a lo,by omega,by omega,by omega⟩

end Talmud.HeirlessTiming
