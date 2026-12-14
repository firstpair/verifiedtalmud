import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:5:21. Rav Huna connects the two parts of the blessing with preservation and burial permission.
MODEL: The first rationale requires preservation, the second permission, and the institution is dated to permission. Track availability of both reasons separately from that date.
-/
namespace Talmud.BetarBlessingComponents
open Catalog

def test (v : Person) (p b : Prop) := v=«rav-huna» ∧ (p ∧ b)

theorem criterion (p b : Prop) :
    b ∧ ¬test «rav-huna» p b ↔ b ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (p b : Prop) :
    ¬test «rav-huna» p b ∧ (test «rav-huna» True b ∨ test «rav-huna» p True) ↔ ¬(p ↔ b) := by
  simp [test] at * <;> grind

end Talmud.BetarBlessingComponents
