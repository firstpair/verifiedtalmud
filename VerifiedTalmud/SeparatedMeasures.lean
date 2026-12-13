import VerifiedTalmud.Catalog

namespace Talmud.SeparatedMeasures
open Catalog

/- SOURCE: Meilah 16b:6–8.
MODELING: Use a common integral scale for the lentil and olive thresholds, with the first strictly smaller. Isolate Rava’s proposed distinction for the eight specified kinds, without extending it to other categories raised in the objection. -/

def reaches (p : Person) (special : Bool) (small large q : Nat) :=
  p = rava ∧ (if special then small else large) ≤ q

theorem gap (x y q : Nat) :
    (reaches rava true x y q ∧ ¬ reaches rava false x y q)
      ↔ x ≤ q ∧ q < y := by
  simp [reaches]

theorem asymmetric (x y : Nat) (h : x < y) :
    (∀ q, reaches rava false x y q → reaches rava true x y q) ∧
    ¬(∀ q, reaches rava true x y q → reaches rava false x y q) := by
  constructor
  · simp [reaches]
    omega
  · intro k
    have := k x ⟨rfl,Nat.le_refl _⟩
    simp [reaches] at this
    omega

theorem translation (x y q k : Nat) :
    (reaches rava true x y q ∧ ¬reaches rava false x y q) ↔
    (reaches rava true (x+k) (y+k) (q+k) ∧ ¬reaches rava false (x+k) (y+k) (q+k)) := by
  rw [gap,gap]
  omega

end Talmud.SeparatedMeasures
