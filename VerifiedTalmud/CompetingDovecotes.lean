import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 2:6:1-2. The Mishnah compares distances between two dovecotes and divides equally at a tie. The discussion qualifies the proximity rule by an intervening road.
MODEL: Assume no public road and two eligible dovecotes within range. Use a straight segment with whole-cubit coordinates, counting shares in halves.
-/
namespace Talmud.CompetingDovecotes
open Catalog

def share (span x n : Nat) := x≤span ∧ ((x<span-x ∧ n=2) ∨ (x=span-x ∧ n=1) ∨ (span-x<x ∧ n=0))

theorem balance (s x a b : Nat) (h : share s x a) (k : share s (s-x) b) :
    a+b=2 ∧ (a=b ↔ 2*x=s) := by
  simp [share] at * <;> omega

theorem possible (s : Nat) :
    (∃ x, share s x 1) ↔ s%2=0 := by
  constructor
  · rintro ⟨x,h⟩; simp [share] at h; omega
  · intro h; exact ⟨s/2, by simp [share]; omega⟩

end Talmud.CompetingDovecotes
