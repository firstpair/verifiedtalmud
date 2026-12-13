import VerifiedTalmud.Catalog

namespace Talmud.GenerationMirror
open Catalog

/- SOURCE: Sanhedrin 75b:6–7.
MODELING: Abaye aligns three ascending and descending generations through the shared term. Use positive offsets and count matched slots, without classifying other relatives. -/

def generationMirror (p : Person) (up : Nat) (down : Nat) := p=abaye ∧ (up=down ∧ 1≤down ∧ down≤3)

theorem criterion (up : Nat) (down : Nat) : generationMirror abaye up down ↔ generationMirror abaye down up := by
  unfold generationMirror at *
  grind

theorem consequence (up : Nat) (down : Nat) (h : generationMirror abaye up down) : generationMirror abaye (up+1) (down+1) ↔ up<3 := by
  unfold generationMirror at *
  grind

end Talmud.GenerationMirror
