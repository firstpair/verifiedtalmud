import VerifiedTalmud.Catalog

namespace Talmud.LoafSubdivisions
open Catalog

/- SOURCE: Ketubot 64b:9.
MODELING: Represent the three successive halves in units allowing exact subdivision. -/

def steps (loaf : Nat) (house : Nat) (body : Nat) (food : Nat) := loaf=2*house ∧ house=2*body ∧ body=2*food

theorem reconstruction (loaf : Nat) (house : Nat) (body : Nat) (food : Nat) : steps loaf house body food → body=2*food ∧ house=4*food ∧ loaf=8*food := by
  unfold steps at *
  grind

theorem strictHierarchy (loaf : Nat) (house : Nat) (body : Nat) (food : Nat) : steps loaf house body food → (0<loaf ↔ food<body ∧ body<house ∧ house<loaf) := by
  unfold steps at *
  grind

end Talmud.LoafSubdivisions
