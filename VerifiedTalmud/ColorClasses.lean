import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 19b:3. Akavya’s inclusion of green is reconciled with four underlying types by comparing the account of black as changed red. Alternatively the four-type reading is rejected.
MODEL: count underlying types, allowing two added appearances to be variants of an existing one. Do not infer biology from the exegetical model.
-/
namespace Talmud.ColorClasses
open Catalog

def count (base : Nat) (newBlack newGreen : Bool) :=
  base + (if newBlack then 1 else 0) + (if newGreen then 1 else 0)

def reconcile (v : Person) (b g : Bool) :=
  v = «akavyah-b-mahalalel» ∧ count 4 b g = 4

theorem bothVariants (b g : Bool) :
    reconcile «akavyah-b-mahalalel» b g ↔ b=false ∧ g=false := by
  cases b <;> cases g <;> simp [reconcile,count]

theorem repeatedType (n : Nat) (b g : Bool) :
    count n b g = n+1 ↔ b ≠ g := by
  cases b <;> cases g <;> simp [count]

theorem refusalNotForced :
    (∃ b g, reconcile «akavyah-b-mahalalel» b g) ∧
      (∃ b g, ¬reconcile «akavyah-b-mahalalel» b g) := by
  exact ⟨⟨false,false,by simp [bothVariants]⟩,⟨false,true,by simp [bothVariants]⟩⟩

end Talmud.ColorClasses
