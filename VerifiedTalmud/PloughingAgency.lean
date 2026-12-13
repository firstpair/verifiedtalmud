import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 4:7:1-2. The cow vow’s extension to others depends on whether the speaker usually ploughs. The field wording is object-wide.
MODEL: Count scheduled uses by the speaker and by others under these two readings.
-/
namespace Talmud.PloughingAgency
open Catalog

def barred (usual field : Prop) (own other n : Nat) := ((usual ∧ ¬field) ∧ n=own) ∨ ((¬usual ∨ field) ∧ n=own+other)

theorem criterion (u : Prop) (o x a b : Nat) (h : barred u False o x a) (k : barred u True o x b) :
    a<b ↔ u ∧ x>0 := by
  simp [barred] at * <;> grind

theorem boundary (u : Prop) (o x n : Nat) (h : barred u False o x n) :
    barred (¬u) False o x n ↔ x=0 := by
  simp [barred] at * <;> grind

end Talmud.PloughingAgency
