import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 131b:7. Hanilai bar Idi in Shmuel's name extends stewardship even to an infant. Compare the joint disposition in 131b:8.
MODEL: Equal portions, accounting only for the direct gift to an outsider. The remaining fund includes the son's ordinary inheritance.
-/
namespace Talmud.CribSteward
open Catalog

def estatePool (report : Person) (joint : Bool) (half : Nat) :=
  if report = «rav-hanilai-b-idi» ∧ joint then half else 2*half

theorem difference (h : Nat) :
    estatePool «rav-hanilai-b-idi» false h -
      estatePool «rav-hanilai-b-idi» true h = h := by
  simp [estatePool]; omega

theorem siblings (h n k : Nat) (hs : 1 ≤ k) (hn : 2 ≤ n)
    (split : estatePool «rav-hanilai-b-idi» true h = n*k) :
    2*k ≤ h ∧ k < h := by
  have e := Nat.mul_le_mul_right k hn
  simp [estatePool] at split; omega

theorem alone (h n k : Nat) (hn : 2 ≤ n)
    (split : estatePool «rav-hanilai-b-idi» false h = n*k) : k ≤ h := by
  have e := Nat.mul_le_mul_right k hn
  simp [estatePool] at split; omega

end Talmud.CribSteward
