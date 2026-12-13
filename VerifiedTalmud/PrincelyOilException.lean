import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:4:1. Shimon treats all Israel as princes for the rose oil exception.
MODEL: Restrict to the two oil cases among Israelites and compare with the preceding actual-prince restriction. No therapeutic claims.
-/
namespace Talmud.PrincelyOilException
open Catalog

def test (v : Person) (extend prince rose : Prop) := v=«shimon-bar-yochai» ∧ (rose → prince ∨ extend)

theorem criterion (p r : Prop) :
    test «shimon-bar-yochai» True p r ∧ ¬test «shimon-bar-yochai» False p r ↔ r ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (e p r : Prop) :
    (test «shimon-bar-yochai» e p r ↔ test «shimon-bar-yochai» e False r) ↔ (p → e ∨ ¬r) := by
  simp [test] at * <;> grind

end Talmud.PrincelyOilException
