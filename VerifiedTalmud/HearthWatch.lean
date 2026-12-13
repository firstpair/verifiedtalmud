import VerifiedTalmud.Catalog
/-! Tamid 26b:6. SOURCE: Abaye answers the apparent mismatch
between two gates and one watcher by common visibility. MODEL:
one-dimensional visibility intervals around two gates, with integral
positions and radii. These are variables, not architectural data. -/
namespace Talmud.HearthWatch
open Catalog

def covers (speaker : Person) (distance left right pos : Nat) :=
  speaker=«abaye» ∧ pos≤distance ∧ pos≤left ∧ distance≤pos+right

theorem feasible (d l r : Nat) :
    (∃ pos, covers «abaye» d l r pos) ↔ d≤l+r := by
  constructor
  · rintro ⟨x,h⟩
    simp [covers] at h
    omega
  · intro h
    exact ⟨d-r,by simp [covers]; omega⟩

theorem range (d l r p : Nat) :
    covers «abaye» d l r p ↔ d-r≤p ∧ p≤min l d := by
  simp [covers]
  omega

theorem symmetric (d l r p : Nat) (h : covers «abaye» d l r p) :
    covers «abaye» d r l (d-p) := by
  simp [covers] at *
  omega

theorem unique (l r p : Nat) :
    covers «abaye» (l+r) l r p ↔ p=l := by
  simp [covers]
  omega

theorem radius (d k : Nat) :
    (∃ pos, covers «abaye» d k k pos) ↔ (d+1)/2≤k := by
  rw [feasible]
  omega

theorem extension (d l r : Nat) (h : ¬ ∃ x, covers «abaye» d l r x) (extra : Nat) :
    (∃ x, covers «abaye» d (l+extra) r x) ↔ d-(l+r)≤extra := by
  rw [feasible] at *
  omega

end Talmud.HearthWatch
