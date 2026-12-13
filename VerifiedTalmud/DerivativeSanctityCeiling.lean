import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 14b:2-3. The limitation on offspring of a permanently blemished animal supports Rava’s contrasting case of direct dedication for value.
MODEL: For an otherwise fit animal require that derivative sanctity not exceed the source. For the independent male dedicated for value require intrinsic sanctity. Treat this as a ceiling only in the derivative case.
-/
namespace Talmud.DerivativeSanctityCeiling
open Catalog

def test (v : Person) (d m s : Prop) := v=«rava» ∧ (((d → s → m) ∧ (¬d → s)))

theorem criterion (d m : Prop) :
    (test «rava» d m True ∧ ¬test «rava» d m False) ↔ ¬d := by
  simp [test] at * <;> grind

theorem boundary (d s : Prop) (h : test «rava» d False s) :
    (d ↔ ¬s) ∧ ¬test «rava» (¬d) False s := by
  simp [test] at * <;> grind

end Talmud.DerivativeSanctityCeiling
