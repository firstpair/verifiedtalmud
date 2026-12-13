import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 3:2:2. Rabbi Hiyya requires the owner’s permission across both borrowing and leasing.
MODEL: Track onward lending and onward hire with independent permission for each proposed use.
-/
namespace Talmud.PermissionToRelend
open Catalog

def test (v : Person) (l h p q : Prop) := v=«rabbi-chiyya» ∧ ((l → p) ∧ (h → q))

theorem criterion (l h p q : Prop) (a : test «rabbi-chiyya» l h p q) :
    (l ∧ h → p ∧ q) ∧ (¬p ∧ ¬q → ¬(l ∨ h)) := by
  simp [test] at * <;> grind

theorem boundary (l h p : Prop) :
    test «rabbi-chiyya» l h p True ∧ ¬test «rabbi-chiyya» l h p False ↔ h ∧ (l → p) := by
  simp [test] at * <;> grind

end Talmud.PermissionToRelend
