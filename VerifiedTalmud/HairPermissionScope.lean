import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 64b:8-11. The discussion separates source of hair from the restriction on age mismatch.
MODEL: Test the two discussed age classes for human hair against the nonhuman case where this age comparison is inapplicable. Ignore independent restrictions.
-/
namespace Talmud.HairPermissionScope
open Catalog

def test (h a b : Prop) := h → (a ↔ b)

theorem criterion (h a b : Prop) :
    ¬test h a b ∧ test False a b ↔ h ∧ ¬(a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (h a b : Prop) :
    test h a b ∧ test h (¬a) b ↔ ¬h := by
  simp [test] at * <;> grind

end Talmud.HairPermissionScope
