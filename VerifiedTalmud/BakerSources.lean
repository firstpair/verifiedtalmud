import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:4:2. Meir explains separate tithing by different bakeries. Judah permits one assessment through an ordinary seller, but not at the exceptional outlet.
MODEL: each loaf has a maker and a type. Test when forms genuinely identify origin and distinguish counting assessments from their amounts.
-/
namespace Talmud.BakerSources
open Catalog

def premises {X : Type} (v : Person) (baker form : X → Nat) :=
  (v = «rabbi-meir» ∧ (∀ x y, baker x = baker y → form x = form y)) ∨
  (v = «rabbi-yehudah-b-ilai» ∧ (∀ x y, baker x = baker y))

theorem differentShapes {X : Type} (b f : X → Nat)
    (m : premises «rabbi-meir» b f) (x y : X) (h : f x ≠ f y) :
    b x ≠ b y ∧ ¬premises «rabbi-yehudah-b-ilai» b f := by
  simp [premises,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at *
  have k : b x ≠ b y := fun e => h (m x y e)
  exact ⟨k,x,y,k⟩

theorem converseFails :
    ∃ b f : Bool → Nat, premises «rabbi-meir» b f ∧
      f true=f false ∧ b true≠b false := by
  exact ⟨fun x => if x then 1 else 0, fun _ => 0, by simp [premises]⟩

def units (v : Person) (special : Prop) (loaves n : Nat) :=
  v = «rabbi-yehudah-b-ilai» ∧ ((special ∧ n=loaves) ∨ (¬special ∧ n=1))

theorem exception (l n : Nat) (s : Prop) (h : units «rabbi-yehudah-b-ilai» s l n) :
    1<n ↔ s ∧ 1<l := by
  unfold units at h
  grind

end Talmud.BakerSources
