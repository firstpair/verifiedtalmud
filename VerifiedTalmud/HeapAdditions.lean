import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 3:1:6. Meir bars additional boxes and heaps. The Sages distinguish boxes from heaps.
MODEL: Only increases over the prescribed configuration.
-/
namespace Talmud.HeapAdditions
open Catalog

def permitted (v : Person) (boxes heaps : Nat) :=
  v=«rabbi-meir» ∧ boxes=0 ∧ heaps=0

theorem conflict (b h : Nat) :
    (h=0 ∧ ¬permitted «rabbi-meir» b h) ↔ h=0 ∧ 0<b := by
  simp [permitted]; omega

theorem aggregate (n : Nat) :
    ((∀ b h, b+h=n → ¬permitted «rabbi-meir» b h) ∧
      (∃ b h, b+h=n ∧ h=0)) ↔ 0<n := by
  constructor
  · rintro ⟨a,b,h,e,z⟩; specialize a b h e; simp [permitted] at a; omega
  · intro k; exact ⟨by intros; simp [permitted]; omega, n,0,rfl,rfl⟩

end Talmud.HeapAdditions
