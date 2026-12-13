import VerifiedTalmud.Catalog

namespace Talmud.BarterMoment
open Catalog
set_option autoImplicit false

/- Model the available evidence as a nonempty interval of possible
   times of death. A time equal to transfer does not establish life. -/
def sufficient (speaker : Person) (take lo hi : Nat) :=
  speaker = «shmuel-(amora)» ∧ ∀ t, lo≤t → t≤hi → take<t

theorem proof (s l h : Nat) (ok : l≤h) :
    sufficient «shmuel-(amora)» s l h ↔ s<l := by
  constructor
  · intro a; exact a.2 l (Nat.le_refl _) ok
  · intro a; exact ⟨rfl,fun t x y => by omega⟩

theorem unresolved (s l h : Nat) (ok : l≤h) :
    ¬sufficient «shmuel-(amora)» s l h ∧ (∃ t, l≤t ∧ t≤h ∧ s<t) ↔ l≤s ∧ s<h := by
  rw [proof _ _ _ ok]
  constructor
  · rintro ⟨a,t,b,c,d⟩; omega
  · intro e; exact ⟨by omega,h,by omega⟩

end Talmud.BarterMoment
