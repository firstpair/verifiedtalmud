import VerifiedTalmud.Catalog
/-! 25a:4. SOURCE Akiva’s western exclusion. MODELING distance in cubits, with the other directions grouped together. -/
namespace Talmud.WestDistance
open Catalog

def allowed (view : Person) (west : Prop) (d : Nat) := view = «rabbi-akiva» ∧ ¬ west ∧ 50 ≤ d

theorem attain (w : Prop) : (∃ d, allowed «rabbi-akiva» w d) ↔ ¬ w := by
  exact ⟨fun h => h.elim fun _ e => e.2.1,fun h => ⟨50,rfl,h,Nat.le_refl _⟩⟩

theorem first (w : Prop) (d : Nat) :
    allowed «rabbi-akiva» w d ∧ ¬ allowed «rabbi-akiva» w (d-1) ↔ ¬ w ∧ d = 50 := by
  simp [allowed]
  grind

theorem increase (w : Prop) (d k : Nat) (h : allowed «rabbi-akiva» w d) : allowed «rabbi-akiva» w (d+k) :=
  ⟨rfl,h.2.1,Nat.le_trans h.2.2 (Nat.le_add_right d k)⟩

end Talmud.WestDistance
