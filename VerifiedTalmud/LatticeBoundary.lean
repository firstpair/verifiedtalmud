import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:3:23. Rabbi Avina reports the lattice condition on the prohibition of outgoing meat.
MODEL: Let e mean entry into the building, r an installed railing, and x passage inside the railing. Only consider the stated outgoing case, treating the building as the boundary if there is no railing.
-/
namespace Talmud.LatticeBoundary
open Catalog

def test (v : Person) (e r x : Prop) := v=«rabbi-avina» ∧ (e ∧ (r → x))

theorem criterion (e x : Prop) :
    test «rabbi-avina» e False x ∧ ¬test «rabbi-avina» e True x ↔ e ∧ ¬x := by
  simp [test] at * <;> grind

theorem boundary (e r : Prop) :
    (test «rabbi-avina» e r True ↔ test «rabbi-avina» e r False) ↔ ¬e ∨ ¬r := by
  simp [test] at * <;> grind

end Talmud.LatticeBoundary
