import VerifiedTalmud.Catalog

namespace Talmud.RestoredOrder
open Catalog
set_option autoImplicit false

/-! SOURCE distinguish the original establishment, loss, and restoration.
MODEL an order by a function assigning each item a position. -/
def restores (who : Person) (before after : Nat → Nat) (first lost later : Nat) :=
  who = «shimon-hapaqoli» ∧ first < lost ∧ lost < later ∧ ∀ i, before i = after i

theorem window (a b : Nat → Nat) (f l : Nat) :
    (∃ g, restores «shimon-hapaqoli» a b f g l) ↔ f+1 < l ∧ a = b := by
  constructor
  · rintro ⟨g,_,x,y,z⟩
    exact ⟨by omega, funext z⟩
  · rintro ⟨h,rfl⟩
    exact ⟨f+1,rfl,by omega,h,fun _ => rfl⟩

theorem preserves_order (a b : Nat → Nat) (f g l i j : Nat)
    (h : restores «shimon-hapaqoli» a b f g l) :
    a i < a j ↔ b i < b j := by
  rw [h.2.2.2 i,h.2.2.2 j]

theorem same_text_insufficient (a : Nat → Nat) (f : Nat) :
    (∃ g, restores «shimon-hapaqoli» a a f g (f+2)) ∧
    ¬∃ g, restores «shimon-hapaqoli» a a f g (f+1) := by
  rw [window,window]
  simp

end Talmud.RestoredOrder
