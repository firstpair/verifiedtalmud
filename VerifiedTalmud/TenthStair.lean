import VerifiedTalmud.Catalog
/-! Sukkah 53b:3. DISPUTE: a step number can denote the
distance descended or the height remaining. MODEL: integer positions
include both endpoints and are counted in complementary directions.
The question is left open in the source. -/
namespace Talmud.TenthStair
open Catalog

def candidate (asker : Person) (stairs label down height : Nat) :=
  asker=«rabbi-yirmeyah» ∧ down+height=stairs ∧ (label=down ∨ label=height)

theorem reflect (s x d h : Nat) :
    candidate «rabbi-yirmeyah» s x d h ↔ candidate «rabbi-yirmeyah» s x h d := by
  simp [candidate,Nat.add_comm,or_comm]

theorem choices (s x d : Nat) :
    (∃ h, candidate «rabbi-yirmeyah» s x d h) ↔ x≤s ∧ (d=x ∨ d=s-x) := by
  constructor
  · rintro ⟨h,H⟩
    simp [candidate] at H
    omega
  · intro H
    exact ⟨s-d,by simp [candidate]; omega⟩

theorem unique (s x : Nat) (le : x≤s) :
    (∀ d h, candidate «rabbi-yirmeyah» s x d h → d=h) ↔ s=2*x := by
  constructor
  · intro H
    have := H x (s-x) (by simp [candidate]; omega)
    omega
  · intro H d h c
    simp [candidate] at c
    omega

theorem alternatives (d h : Nat) :
    candidate «rabbi-yirmeyah» 15 10 d h ↔ (d=5 ∧ h=10) ∨ (d=10 ∧ h=5) := by
  simp [candidate]
  omega

theorem side (d h : Nat) (v : candidate «rabbi-yirmeyah» 15 10 d h) :
    (h<d ↔ d=10) ∧ (d<h ↔ h=10) := by
  rw [alternatives] at v
  omega

theorem indistinguishable (s x d h : Nat) (v : candidate «rabbi-yirmeyah» s x d h) :
    candidate «rabbi-yirmeyah» s (s-x) d h := by
  simp [candidate] at *
  omega

end Talmud.TenthStair
