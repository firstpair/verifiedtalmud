import VerifiedTalmud.Catalog

namespace Talmud.ReliableMarker
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:1:6.
MODELING: Model Samuel bar Nahman's fixed-stone inference as protecting the marker's location. Assume an attached marker stays fixed and allow a detached one to move. No claim that every loose marker moves. -/

def stable (p : Person) (originalSite : Nat) (newSite : Nat) (attached : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (attached → newSite=originalSite)

def misplaced (originalSite : Nat) (newSite : Nat) := newSite≠originalSite

theorem reverseTest (originalSite : Nat) (newSite : Nat) (attached : Prop) : stable «rabbi-shmuel-b-nahmani» originalSite newSite attached → misplaced originalSite newSite → ¬attached := by
  unfold stable misplaced at *
  grind

theorem robustMarking (originalSite : Nat) (attached : Prop) : (∀ s, stable «rabbi-shmuel-b-nahmani» originalSite s attached → s=originalSite) ↔ attached := by
  unfold stable
  constructor
  · intro h; specialize h (originalSite+1); grind
  · grind

end Talmud.ReliableMarker
