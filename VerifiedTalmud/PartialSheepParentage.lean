import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 80a:1-4. Rav Pappa’s explanation distinguishes Rabbi Eliezer’s exclusion of partial status from the inclusive reading.
MODEL: Take a domestic mother and wild sire, with hypothetical units of ancestry. Zero paternal contribution models disregarding the sire. No actual weights are asserted.
-/
namespace Talmud.PartialSheepParentage
open Catalog

def test (v w : Person) (i : Prop) (m s : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rav-pappa» ∧ (0<m ∧ (i ∨ m=m+s))

theorem criterion (m s : Nat) :
    test «rabbi-eliezer-b-hyrcanus» «rav-pappa» True m s ∧ ¬test «rabbi-eliezer-b-hyrcanus» «rav-pappa» False m s ↔ 0<m ∧ 0<s := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rav-pappa»] at * <;> grind

theorem boundary (m s k : Nat) (h : test «rabbi-eliezer-b-hyrcanus» «rav-pappa» True m s) :
    test «rabbi-eliezer-b-hyrcanus» «rav-pappa» False (m+k) (s-k) ↔ s≤k := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rav-pappa»] at * <;> grind

end Talmud.PartialSheepParentage
