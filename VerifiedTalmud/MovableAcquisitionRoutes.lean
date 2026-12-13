import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:5:1. Drawing movables is supplemented by acquisition together with realty.
MODEL: Require both a valid acquisition of the land and inclusion of the movable for the supplementary route.
-/
namespace Talmud.MovableAcquisitionRoutes
open Catalog

def test (d l m : Prop) := d ∨ l ∧ m

theorem criterion (d l m : Prop) :
    test d l m ∧ ¬test d False m ↔ ¬d ∧ l ∧ m := by
  simp [test] at * <;> grind

theorem boundary (d l m n : Prop) :
    test d l m ∧ test d l n ↔ test d l (m ∧ n) := by
  simp [test] at * <;> grind

end Talmud.MovableAcquisitionRoutes
