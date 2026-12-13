import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 45b:1-3. Shimon compares overlapping limits with a courtyard joining two outer courts separately.
MODEL: Model the three four-cubit spaces as half-open intervals ordered by left endpoint. Only positive overlap supplies a shared space.
-/
namespace Talmud.MiddleOverlap
open Catalog

def common (v : Person) (x y : Nat) :=
  v=«shimon-bar-yochai» ∧ x≤y ∧ y<x+4

theorem range (a c : Nat) :
    (∃ b, common «shimon-bar-yochai» a b ∧ common «shimon-bar-yochai» b c ∧ ¬common «shimon-bar-yochai» a c) ↔ a+4≤c ∧ c≤a+6 := by
  constructor
  · rintro ⟨b,h,k,l⟩; simp [common] at *; omega
  · intro h; exact ⟨a+3,by simp [common]; omega⟩

theorem extreme (a b : Nat) (h : common «shimon-bar-yochai» a b) (k : common «shimon-bar-yochai» b (a+6)) :
    b=a+3 := by
  unfold common at *; omega

theorem bridgeCount (a c : Nat) (h : a+4≤c) :
    (∃ b, (common «shimon-bar-yochai» a b ∧ common «shimon-bar-yochai» b c) ∧
      ∀ y, (common «shimon-bar-yochai» a y ∧ common «shimon-bar-yochai» y c) → y=b) ↔ c=a+6 := by
  constructor
  · rintro ⟨b, hb, uniq⟩
    have l := uniq (a+3) (by unfold common at hb; exact ⟨⟨rfl,by omega,by omega⟩,⟨rfl,by omega,by omega⟩⟩)
    have r := uniq (c-3) (by unfold common at hb; exact ⟨⟨rfl,by omega,by omega⟩,⟨rfl,by omega,by omega⟩⟩)
    omega
  · intro hc
    refine ⟨a+3, by simp [common]; omega, ?_⟩
    intro b k
    unfold common at k
    omega

end Talmud.MiddleOverlap
