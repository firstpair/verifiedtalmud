import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 55a:1. Samuel limits acquisition to the struck place. Rav Huna in Rav's name reports acquisition of the whole field. Compare Huna bar Avin on the second possessor at 55a:2.
MODEL: One effective act on a single available field. Distinguish the extent of acquisition from protection against removal.
-/
namespace Talmud.FieldPossession
open Catalog

def area (v : Person) (field spot : Nat) :=
  if v = «shmuel-(amora)» then spot else field

theorem difference (n k : Nat) (h : k ≤ n) :
    area «rav» n k - area «shmuel-(amora)» n k + k = n := by
  simp [area, «rav», «shmuel-(amora)»]
  omega

theorem strict (n k : Nat) (h : k ≤ n) :
    area «rav» n k ≠ area «shmuel-(amora)» n k ↔ k < n := by
  simp [area, «rav», «shmuel-(amora)»]
  omega

def retains (report : Person) (acquired after : Nat) :=
  report = «rav-huna-b-avin» ∧ after = acquired

theorem noExtentInference (n k : Nat) (pos : 0 < k) (small : k < n) :
    ∃ a b, retains «rav-huna-b-avin» (area «rav» n k) a ∧
      retains «rav-huna-b-avin» (area «shmuel-(amora)» n k) b ∧ 0 < b ∧ b < a := by
  exact ⟨n,k,by simp [retains,area, «rav», «shmuel-(amora)», pos,small]⟩

end Talmud.FieldPossession
