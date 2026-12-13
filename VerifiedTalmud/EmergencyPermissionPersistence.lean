import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:1:16. The emergency allowance is explained by the wolves and the lack of a subsequent court revocation.
MODEL: Track continuation after the emergency as survival of a previously granted allowance. A later time has a nondecreasing record of revocation. Do not assume that any emergency creates a rule.
-/
namespace Talmud.EmergencyPermissionPersistence
open Catalog

def test (v : Person) (g r : Prop) := v=«rabbi-yannai» ∧ (g ∧ ¬r)

theorem criterion (g r s : Prop) (h : r → s) (q : test «rabbi-yannai» g s) :
    test «rabbi-yannai» g r ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (g r s : Prop) :
    (test «rabbi-yannai» g r ∧ ¬test «rabbi-yannai» g s) ↔ g ∧ ¬r ∧ s := by
  simp [test] at * <;> grind

end Talmud.EmergencyPermissionPersistence
