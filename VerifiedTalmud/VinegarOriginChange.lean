import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:1:14. Rabbi Yehuda’s earlier exemption for vinegar is reconciled with after-wine liability by changed valuation of grape residue.
MODEL: Model the offered explanation with x for sour wine rather than after-wine and a for plentiful grapes making the residue insignificant. A wine source or valued residue creates the stated obligation.
-/
namespace Talmud.VinegarOriginChange
open Catalog

def test (v : Person) (x a : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (x ∨ ¬a)

theorem criterion (x : Prop) :
    test «rabbi-yehudah-b-ilai» x False ∧ ¬test «rabbi-yehudah-b-ilai» x True ↔ ¬x := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) :
    test «rabbi-yehudah-b-ilai» True a ∧ ¬test «rabbi-yehudah-b-ilai» False a ↔ a := by
  simp [test] at * <;> grind

end Talmud.VinegarOriginChange
