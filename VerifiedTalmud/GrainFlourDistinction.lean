import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 17a:5-6. Rabbi Yirmeya’s reading of Rabbi Shimon distinguishes any amount for one consequence from an olive bulk for an offering.
MODEL: Use positive integral units and an arbitrary positive number of units for an olive bulk. Hold all other conditions for each separate comparison fixed. Do not read the whole-kernel argument as excluding flour.
-/
namespace Talmud.GrainFlourDistinction
open Catalog

def test (v w : Person) (o : Prop) (n x : Nat) := v=«shimon-bar-yochai» ∧ w=«rabbi-yirmeyah» ∧ (0<n ∧ (o → x≤n))

theorem criterion (n x : Nat) :
    (test «shimon-bar-yochai» «rabbi-yirmeyah» False n x ∧ ¬test «shimon-bar-yochai» «rabbi-yirmeyah» True n x) ↔ 0<n ∧ n<x := by
  simp [test,«shimon-bar-yochai»,«rabbi-yirmeyah»] at * <;> grind

theorem boundary (n x k : Nat) (q : test «shimon-bar-yochai» «rabbi-yirmeyah» False n x) :
    test «shimon-bar-yochai» «rabbi-yirmeyah» True (n+k) x ↔ x-n≤k := by
  simp [test,«shimon-bar-yochai»,«rabbi-yirmeyah»] at * <;> grind

end Talmud.GrainFlourDistinction
