import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 7a:13-14. Rav Nahman bar Yitzhak distinguishes the final opportunity to intercalate from an earlier Purim cutoff.
MODEL: Use a common day scale for the last eligible day under each reading. Avoid assumptions about inclusion of Purim itself.
-/
namespace Talmud.AdarExtensionWindow
open Catalog

def test (v : Person) (p a d : Nat) := v=«rav-nahman-b-yitzhak» ∧ (p<d ∧ d≤a)

theorem criterion (p a d k : Nat) (h : test «rav-nahman-b-yitzhak» p a d) :
    test «rav-nahman-b-yitzhak» p a (d+k) ↔ k≤a-d := by
  simp [test] at * <;> grind

theorem boundary (p a : Nat) :
    (∃ d : Nat, test «rav-nahman-b-yitzhak» p a d) ↔ p<a := by
  constructor
  · rintro ⟨d,h⟩
    grind [test]
  · intro h
    exact ⟨a,by grind [test]⟩

end Talmud.AdarExtensionWindow
