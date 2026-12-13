import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 48b:11-12. Rav Ashi dissolves conflicting default readings by distinguishing her courtyard from his.
MODEL: Assume exactly one owner, and a declared purpose when present overrides the presumption. Track marriage purpose rather than inheritance as such.
-/
namespace Talmud.CourtyardPresumptions
open Catalog

def test (v : Person) (h s m : Prop) := v=«rav-ashi» ∧ ((s ∧ m ∨ ¬s ∧ h))

theorem criterion (h s m : Prop) :
    (test «rav-ashi» h s m ↔ test «rav-ashi» (¬h) s m) ↔ s := by
  simp [test] at * <;> grind

theorem boundary (h m : Prop) :
    (test «rav-ashi» h True m ↔ test «rav-ashi» h False m) ↔ (h ↔ m) := by
  simp [test] at * <;> grind

end Talmud.CourtyardPresumptions
