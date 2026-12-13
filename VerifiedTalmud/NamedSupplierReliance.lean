import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 6:4:2. Rabbi Yose distinguishes specifying the supplier from promising to pay for the purchase.
MODEL: Test payment assurance as a necessary condition in this reported case, allowing other independent reasons for distrust.
-/
namespace Talmud.NamedSupplierReliance
open Catalog

def test (v : Person) (p n : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((n → p))

theorem criterion (p n : Prop) (q : test «rabbi-yose-b-chalafta» p n) (h : ¬p) :
    ¬n ∧ ¬test «rabbi-yose-b-chalafta» p True := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) :
    test «rabbi-yose-b-chalafta» p True ∧ test «rabbi-yose-b-chalafta» p False ↔ p := by
  simp [test] at * <;> grind

end Talmud.NamedSupplierReliance
