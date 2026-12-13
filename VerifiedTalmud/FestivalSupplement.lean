import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:3:1–2. The House of Hillel's permission to add second tithe
is contrasted with using only tithe. Ulla's analogy requires a principal.
MODEL: value version per notes 110–112 with arbitrary positive minimum,
not the separate question of how many animals to purchase.
-/

namespace Talmud.FestivalSupplement
open Catalog

def plan (source : Person) (base funds tithe price : Nat) :=
  source = «ulla-bar-yishmael» ∧
  ∃ x y, base ≤ x ∧ x ≤ funds ∧ y ≤ tithe ∧ x+y = price

theorem feasibility (b f t p : Nat) :
    plan «ulla-bar-yishmael» b f t p ↔ b ≤ f ∧ b ≤ p ∧ p ≤ f+t := by
  constructor
  · rintro ⟨_, x, y, _, _, _, _⟩
    omega
  · intro h
    exact ⟨rfl,min f p,p-f,by omega,by omega,by omega,by omega⟩

theorem limitedCredit (b f t p : Nat) :
    (plan «ulla-bar-yishmael» b f t p ∧ f < p) ↔
    b ≤ f ∧ 0 < p-f ∧ p-f ≤ t := by
  rw [feasibility]
  omega

theorem excessCannotSubstitute (b f p : Nat) :
    (∃ t, plan «ulla-bar-yishmael» b f t p) ↔ b ≤ min f p := by
  constructor
  · rintro ⟨t,h⟩
    rw [feasibility] at h
    omega
  · intro h
    exact ⟨p,(feasibility ..).mpr (by omega)⟩

theorem twoObligations (b f t p q : Nat) (hp : b ≤ p) (hq : b ≤ q) :
    (∃ x y, x ≤ f ∧ y ≤ t ∧ plan «ulla-bar-yishmael» b x y p ∧
      plan «ulla-bar-yishmael» b (f-x) (t-y) q) ↔
    plan «ulla-bar-yishmael» (2*b) f t (p+q) := by
  simp only [feasibility]
  constructor
  · rintro ⟨x,y,_,_,_,_⟩
    omega
  · intro h
    exact ⟨min p (f-b),p-(f-b),by omega,by omega,by omega,by omega⟩

end Talmud.FestivalSupplement
