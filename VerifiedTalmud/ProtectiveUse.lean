import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 11b:11-13. Rabbi Zeira invokes a view disregarding mere prevention of soiling. Examination and counting are distinct purposes.
MODEL: Test recognized use under the proposed explanation only.
-/
namespace Talmud.ProtectiveUse
open Catalog

def test (v : Person) (examine count prevent : Prop) := examine ∨ count ∨ (v≠«rav-zera» ∧ prevent)

theorem gap (e c p : Prop) :
    ((e ∨ c ∨ p) ∧ ¬test «rav-zera» e c p) ↔ ¬e ∧ ¬c ∧ p := by
  simp [test] at * <;> grind

theorem substitute (e c : Prop) :
    (test «rav-zera» e c True ∧ ¬test «rav-zera» False c True) ↔ e ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.ProtectiveUse
