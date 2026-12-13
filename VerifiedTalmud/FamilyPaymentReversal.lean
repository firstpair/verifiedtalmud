import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:2:2. Rabban Shimon ben Gamliel allows fulfillment toward the family after death and the parallel reverses payer and recipient for betrothal.
MODEL: Test exact two-hundred payments in the specified direction without merging the legal effects.
-/
namespace Talmud.FamilyPaymentReversal
open Catalog

def test (v : Person) (d : Prop) (x y : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (d ∧ x=200 ∧ y=0 ∨ ¬d ∧ y=200 ∧ x=0)

theorem criterion (x y : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» True x y ↔ test «rabban-shimon-b-gamliel-(ii)» False y x := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (x y : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» d x y) :
    x+y=200 ∧ ¬test «rabban-shimon-b-gamliel-(ii)» (¬d) x y := by
  simp [test] at * <;> grind

end Talmud.FamilyPaymentReversal
