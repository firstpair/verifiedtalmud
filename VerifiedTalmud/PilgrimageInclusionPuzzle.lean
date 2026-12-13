import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:1:8. Rabbi Yirmeyah and Ayvu bar Naggari discuss inclusion and exclusion, answered by a future eligibility distinction.
MODEL: Represent the later proposed distinction as an exception for childhood only if eventual eligibility is assumed. No general statement about disability.
-/
namespace Talmud.PilgrimageInclusionPuzzle
open Catalog

def test (v w : Person) (a c f : Prop) := v=«rabbi-yirmeyah» ∧ w=«rebbi-ayvu-b-naggari» ∧ (a ∨ (c ∧ f))

theorem criterion (a c : Prop) :
    test «rabbi-yirmeyah» «rebbi-ayvu-b-naggari» a c True ∧ ¬test «rabbi-yirmeyah» «rebbi-ayvu-b-naggari» a c False ↔ c ∧ ¬a := by
  simp [test,«rabbi-yirmeyah»,«rebbi-ayvu-b-naggari»] at * <;> grind

theorem boundary (a c f : Prop) (h : ¬a) (q : ¬f) :
    ¬test «rabbi-yirmeyah» «rebbi-ayvu-b-naggari» a c f ∧ ¬test «rabbi-yirmeyah» «rebbi-ayvu-b-naggari» a (¬c) f := by
  simp [test,«rabbi-yirmeyah»,«rebbi-ayvu-b-naggari»] at * <;> grind

end Talmud.PilgrimageInclusionPuzzle
