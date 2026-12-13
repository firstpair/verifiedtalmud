import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 64a:4-6. Rabbi Akiva distinguishes the retained pit from a separately sold pit and acknowledges express reservation.
MODEL: Compare the need to purchase access under Akiva versus the Sages. The house-sale flag selects a retained pit. Express reservation is relevant only when the house changes hands.
-/
namespace Talmud.ReservedAccessReversal
open Catalog

def test (v : Person) (a h r : Prop) := v=«rabbi-akiva» ∧ ((a ∧ h ∧ ¬r ∨ ¬a ∧ ¬h))

theorem criterion (h r : Prop) :
    (test «rabbi-akiva» True h r ↔ test «rabbi-akiva» False h r) ↔ h ∧ r := by
  simp [test] at * <;> grind

theorem boundary (a h : Prop) :
    test «rabbi-akiva» a h False ∧ ¬test «rabbi-akiva» a h True ↔ a ∧ h := by
  simp [test] at * <;> grind

end Talmud.ReservedAccessReversal
