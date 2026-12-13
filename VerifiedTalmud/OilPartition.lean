import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 106b:8. Rava's comparison of the Rabbis and Rabbi in 106b:7–8.
MODEL: One log per tenth versus one per offering. Count positive portions only.
-/
namespace Talmud.OilPartition
open Catalog

def oil (v : Person) (fixed : Bool) (n : Nat) :=
  if v = «rabi» ∧ fixed then 1 else n

theorem splitTest (a b : Nat) (fixed : Bool) :
    oil «rabi» fixed (a+b) = oil «rabi» fixed a + oil «rabi» fixed b ↔ fixed = false := by
  cases fixed <;> simp [oil]

theorem noCommon (n : Nat) (h : 2 ≤ n) :
    ¬ ∃ k, oil «rabi» true n = k ∧ ∀ a b, 0 < a → 0 < b → a+b=n →
       oil «rabi» true a + oil «rabi» true b = k := by
  rintro ⟨k, hk, H⟩
  have hh := H 1 (n-1) (by decide) (by omega) (by omega)
  simp [oil] at hk hh
  omega

end Talmud.OilPartition
