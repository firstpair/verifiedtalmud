import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 15b:1-2. Rabbi Ami proposes a wider gap. Rava places the fit roofing crosswise even at equality.
MODEL: Idealized comparison of widths. Extra counts only fit material gained by crossing. No physical guarantee of a particular overlap.
-/
namespace Talmud.SkewerCrossing
open Catalog

def sufficient (v : Person) (gap rod extra : Nat) :=
  rod < gap + (if v=«rava» then extra else 0)

theorem difference (g r x : Nat) :
    sufficient «rava» g r x ∧ ¬ sufficient «rabbi-ammi» g r x ↔ g≤r ∧ r-g<x := by
  simp [sufficient,«rava»,«rabbi-ammi»] <;> omega

theorem least (g r x : Nat) (h : g≤r) :
    sufficient «rava» g r (x+1) ∧ ¬ sufficient «rava» g r x ↔ x=r-g := by
  simp [sufficient] <;> omega

end Talmud.SkewerCrossing
