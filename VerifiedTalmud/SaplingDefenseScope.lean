import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 91b:13-14. Rav restricts the claimed instruction defense to property already designated for removal.
MODEL: Test only the reported defense against the unrestricted reading in the baraita. Prior designation and a claimed instruction are kept distinct.
-/
namespace Talmud.SaplingDefenseScope
open Catalog

def test (v : Person) (c d : Prop) := v=«rav» ∧ (c ∧ d)

theorem criterion (c d : Prop) :
    c ∧ ¬test «rav» c d ↔ c ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (c d : Prop) :
    (test «rav» c d ↔ test «rav» (¬c) d) ↔ ¬d := by
  simp [test] at * <;> grind

end Talmud.SaplingDefenseScope
