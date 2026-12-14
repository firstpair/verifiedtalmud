import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 61b:4-7. Rabbi Akiva’s measurement distinguishes physical residence from depositing food in an inhabited cave.
MODEL: Measure on one ray with b cubits from deposit to edge. A person present can traverse the cave before counting two thousand cubits.
-/
namespace Talmud.InhabitedCaveLimit
open Catalog

def test (v : Person) (h : Prop) (b x : Nat) := v=«rabbi-akiva» ∧ ((h ∧ x≤b+2000 ∨ ¬h ∧ x≤2000))

theorem criterion (b x : Nat) :
    test «rabbi-akiva» True b x ∧ ¬test «rabbi-akiva» False b x ↔ 2000<x ∧ x≤2000+b := by
  simp [test] at * <;> grind

theorem boundary (b d : Nat) :
    test «rabbi-akiva» False b (b+d) ↔ b≤2000 ∧ d≤2000-b := by
  simp [test] at * <;> grind

end Talmud.InhabitedCaveLimit
