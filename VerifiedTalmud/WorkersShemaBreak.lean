import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 16a:10-13. Rav Sheshet’s interruption of work is reconciled with the permission to work by distinguishing the two paragraphs.
MODEL: For an otherwise valid recitation suppose a single pause from the start of the first paragraph. Let the second follow immediately and measure in common units.
-/
namespace Talmud.WorkersShemaBreak
open Catalog

def test (v : Person) (a b p : Nat) := v=«rav-sheshet» ∧ (0<a ∧ 0<b ∧ a≤p ∧ p≤a+b)

theorem criterion (a b p : Nat) (h : test «rav-sheshet» a b p) :
    a+b-p≤b ∧ (a+b-p=b ↔ p=a) := by
  simp [test] at * <;> grind

theorem boundary (a b p : Nat) (h : test «rav-sheshet» a b p) :
    test «rav-sheshet» a b (p+1) ↔ 0<a+b-p := by
  simp [test] at * <;> grind

end Talmud.WorkersShemaBreak
