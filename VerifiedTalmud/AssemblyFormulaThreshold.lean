import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 50a:10-12. Rav Yosef separates Yose the Galilean’s graded formula from Akiva’s common formula.
MODEL: Use ordinal labels for the ten, hundred, thousand and ten-thousand tiers of an already eligible assembly.
-/
namespace Talmud.AssemblyFormulaThreshold
open Catalog

def test (v : Person) (size tier : Nat) := 10≤size ∧ (v=«rabbi-yose-hagelili» ∧ tier=(if size<100 then 1 else if size<1000 then 2 else if size<10000 then 3 else 4) ∨ v=«rabbi-akiva» ∧ tier=1)

theorem criterion (s t : Nat) :
    test «rabbi-yose-hagelili» s t ∧ test «rabbi-akiva» s t ↔ 10≤s ∧ s<100 ∧ t=1 := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem boundary (s t u : Nat) (_h : test «rabbi-yose-hagelili» s t) (_k : test «rabbi-yose-hagelili» (s+1) u) :
    t≠u ↔ s=99 ∨ s=999 ∨ s=9999 := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

end Talmud.AssemblyFormulaThreshold
