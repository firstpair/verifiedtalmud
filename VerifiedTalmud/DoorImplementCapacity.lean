import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 102a:11-12. Rabbi Pedat’s beam and Shmuel’s mortar retain implement status despite exceptional size.
MODEL: Test proposed limits on bearers and capacity in adrivas, applying each only to its own example. These constraints on proposed caps impose no general rule about size.
-/
namespace Talmud.DoorImplementCapacity
open Catalog

def test (v : Person) (b a : Nat) := v=«rabbi-pedat» ∧ 10≤b ∨ v=«shmuel-(amora)» ∧ 1≤a

theorem criterion (b a : Nat) (h : test «rabbi-pedat» b a) (j : test «shmuel-(amora)» b a) :
    ¬test «rabbi-pedat» (b-1) a ∧ ¬test «shmuel-(amora)» b (a-1) ↔ b=10 ∧ a=1 := by
  simp [test,«rabbi-pedat»,«shmuel-(amora)»] at * <;> grind

theorem boundary (b a : Nat) :
    (test «rabbi-pedat» b a ∧ test «shmuel-(amora)» b a) ↔ (∀ i j : Nat, i≤10 → j≤1 → i≤b ∧ j≤a) := by
  simp [test,«rabbi-pedat»,«shmuel-(amora)»]
  exact ⟨fun h i j u t => ⟨Nat.le_trans u h.1,Nat.le_trans t h.2⟩, fun h => h 10 1 (by decide) (by decide)⟩

end Talmud.DoorImplementCapacity
