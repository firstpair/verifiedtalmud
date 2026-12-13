import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 24a:1-2. Rabbi Yirmeya’s offset requirement is reconciled with Rabbi Hiyya’s pouch under the head.
MODEL: Represent the projected head by a half-open interval starting at zero. The pouch starts below it and the bulge containing the objects is displaced toward the outer edge.
-/
namespace Talmud.PillowOffsetReconciliation
open Catalog

def test (v w : Person) (h x d : Nat) := v=«rabbi-yirmeyah» ∧ w=«rabbi-chiyya» ∧ (x<h ∧ h≤x+d)

theorem criterion (h x d : Nat) :
    test «rabbi-yirmeyah» «rabbi-chiyya» h x d ↔ x<h ∧ h-x≤d := by
  simp [test,«rabbi-yirmeyah»,«rabbi-chiyya»] at * <;> grind

theorem boundary (h x : Nat) (q : x<h) :
    test «rabbi-yirmeyah» «rabbi-chiyya» h x (h-x) ∧ ¬test «rabbi-yirmeyah» «rabbi-chiyya» h x (h-x-1) := by
  simp [test,«rabbi-yirmeyah»,«rabbi-chiyya»] at * <;> grind

end Talmud.PillowOffsetReconciliation
