import VerifiedTalmud.Catalog

namespace Talmud.DawnReport
open Catalog

/- SOURCE: Jerusalem Yoma 3:1:1–4.
MODELING: Use an abstract light threshold for each part of the eastern sky.
The challenge to retrospective verification is modeled by monotone
illumination without any claim about physical rates or actual times. -/

variable {Region : Type}

def full (asker : Person) (onset : Region → Nat) (atTime : Nat) :=
  asker = «mathatias-b-samuel» ∧ ∀ r, onset r ≤ atTime

theorem persistence (onset : Region → Nat) (early late : Nat) (h : early ≤ late)
    (a : full «mathatias-b-samuel» onset early) :
    full «mathatias-b-samuel» onset late := by
  exact ⟨rfl,fun r => Nat.le_trans (a.2 r) h⟩

theorem oneRegion (onset : Region → Nat) (r : Region) :
    (∀ t, onset r ≤ t → full «mathatias-b-samuel» onset t) ↔
      ∀ s, onset s ≤ onset r := by
  constructor
  · exact fun h => (h _ (Nat.le_refl _)).2
  · exact fun k t h => ⟨rfl,fun s => Nat.le_trans (k s) h⟩

theorem retrospective [Nonempty Region] (early late : Nat) (h : early ≤ late) :
    (∀ onset : Region → Nat, full «mathatias-b-samuel» onset late →
      full «mathatias-b-samuel» onset early) ↔ early = late := by
  constructor
  · intro k
    obtain ⟨r⟩ := ‹Nonempty Region›
    exact Nat.le_antisymm h ((k (fun _ => late) ⟨rfl,fun _ => Nat.le_refl _⟩).2 r)
  · intro e
    subst late
    exact fun _ => id

theorem lateWindow (onset : Region → Nat) (early late : Nat)
    (h : full «mathatias-b-samuel» onset late) :
    ¬ full «mathatias-b-samuel» onset early ↔
      ∃ r, early < onset r ∧ onset r ≤ late := by
  constructor
  · intro k
    apply Classical.byContradiction
    intro e
    apply k
    exact ⟨rfl,fun r => Nat.le_of_not_lt (fun a => e ⟨r,a,h.2 r⟩)⟩
  · rintro ⟨r,hr,_⟩ k
    exact Nat.not_lt_of_ge (k.2 r) hr

end Talmud.DawnReport
