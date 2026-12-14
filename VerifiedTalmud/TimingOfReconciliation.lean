import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:2:4. Rabbi Mattaniah separates earlier and later states to reconcile the apparently contrary traditions.
MODEL: Use ordered case indices with the stated transition as a boundary, including the boundary in the later class. Model only the passage’s ancient distinction, with no biological claim.
-/
namespace Talmud.TimingOfReconciliation
open Catalog

def test (v : Person) (p : Prop) (t x : Nat) := v=«rebbi-mattaniah» ∧ (((p ↔ x<t)))

theorem criterion (t x y : Nat) (h : test «rebbi-mattaniah» True t x) (q : test «rebbi-mattaniah» False t y) :
    x<y ∧ t-x≤y-x := by
  simp [test] at * <;> grind

theorem boundary (t x y : Nat) :
    (test «rebbi-mattaniah» True t x ∧ test «rebbi-mattaniah» False t y) ↔ x+1≤t ∧ t≤y := by
  simp [test] at * <;> grind

end Talmud.TimingOfReconciliation
