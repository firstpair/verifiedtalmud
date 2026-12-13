import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 64b:2-3. Rav Naḥman prefers worship practice over group membership as a test for revocation.
MODEL: Compare the criteria for a resident in the proposed class, not a final disposition.
-/
namespace Talmud.RevocationStatus
open Catalog

def test (v : Person) (practices : Prop) := v=«rav-nachman-b-yaakov» ∧ practices

theorem gap (p m : Prop) :
    (m ∧ ¬test «rav-nachman-b-yaakov» p) ↔ m ∧ ¬p := by
  simp [test] at * <;> grind

theorem independence (p q : Prop) :
    ¬(test «rav-nachman-b-yaakov» p ↔ test «rav-nachman-b-yaakov» q) ↔ ((p ∧ ¬q) ∨ (q ∧ ¬p)) := by
  simp [test] at * <;> grind

end Talmud.RevocationStatus
