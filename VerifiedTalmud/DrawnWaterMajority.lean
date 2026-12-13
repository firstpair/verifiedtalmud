import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 13b:9. The Mishnah distinguishes immersion of head and majority in drawn water from three log falling on them.
MODEL: Fix head coverage in each case. Model covered and uncovered body units, with a separate three-log condition only for the falling-water clause.
-/
namespace Talmud.DrawnWaterMajority
open Catalog

def test (f : Prop) (a b l : Nat) := b<a ∧ (f → 3≤l)

theorem criterion (a b l : Nat) :
    test False a b l ∧ ¬test True a b l ↔ b<a ∧ l<3 := by
  simp [test] at * <;> grind

theorem boundary (a b l k : Nat) (h : test True a b l) :
    test True (a-k) (b+k) l ↔ 2*k<a-b := by
  simp [test] at * <;> grind

end Talmud.DrawnWaterMajority
