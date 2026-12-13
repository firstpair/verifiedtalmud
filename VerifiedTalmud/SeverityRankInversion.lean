import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:1:5. Rabbi Abbahu reports Rabbi Yose ben Hanina on contrasting directions of leniency in two expositions.
MODEL: Use abstract severity ranks of the two categories in order of first appearance. Compare the Rabbis’ strict ordering and the reverse in Rabbi Shimon’s exposition, without completing either scale.
-/
namespace Talmud.SeverityRankInversion
open Catalog

def test (v w : Person) (r : Prop) (x y : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yose-b-chanina» ∧ ((r ∧ y<x ∨ ¬r ∧ x<y))

theorem criterion (x y : Nat) :
    (test «rabbi-abahu» «rabbi-yose-b-chanina» True x y ∨ test «rabbi-abahu» «rabbi-yose-b-chanina» False x y) ↔ x≠y := by
  simp [test,«rabbi-abahu»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (r : Prop) (x y : Nat) (q : test «rabbi-abahu» «rabbi-yose-b-chanina» r x y) :
    ¬test «rabbi-abahu» «rabbi-yose-b-chanina» (¬r) x y ∧ test «rabbi-abahu» «rabbi-yose-b-chanina» (¬r) y x := by
  simp [test,«rabbi-abahu»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.SeverityRankInversion
