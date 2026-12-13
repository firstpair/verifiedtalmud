import VerifiedTalmud.Catalog

namespace Talmud.ArbitratorPicks
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:3:3.
MODELING: Yohanan interprets the documents as selections by the two parties. Model two nomination slots, without assuming whether the nominees must be different or who chooses any further judge. -/

def recorded (reporter : Person) (left right : Nat) :=
  reporter = «rabbi-yochanan-b-napacha» ∧ left=1 ∧ right=1

theorem reconstruct (l r : Nat) :
    recorded «rabbi-yochanan-b-napacha» l r ↔ l+r=2 ∧ l=r := by
  simp [recorded]
  omega

theorem totalsInsufficient :
    ¬∃ f : Nat → Prop, ∀ l r, f (l+r) ↔ recorded «rabbi-yochanan-b-napacha» l r := by
  rintro ⟨f,h⟩
  have a := h 1 1
  have b := h 0 2
  simp [recorded] at a b
  contradiction

theorem completion (l r : Nat) :
    (∃ a b, recorded «rabbi-yochanan-b-napacha» (l+a) (r+b)) ↔ l≤1 ∧ r≤1 := by
  constructor
  · rintro ⟨a,b,h⟩
    simp [recorded] at h
    omega
  · intro h
    exact ⟨1-l,1-r,by simp [recorded]; omega⟩

end Talmud.ArbitratorPicks
