import VerifiedTalmud.Catalog
/-! 5:3:1. The shared utensil follows the area available to all brothers. Compare with assignment to one. -/
namespace Talmud.SharedBoundaries
open Catalog

def shared (a b : Nat → Prop) (x : Nat) := a x ∧ b x
theorem exact (a b : Nat → Prop) :
    (∀ x, shared a b x ↔ a x) ↔ (∀ x, a x → b x) := by
  constructor
  · exact fun h x hx => ((h x).mpr hx).2
  · exact fun h x => ⟨fun g => g.1,fun g => ⟨g,h x g⟩⟩
theorem more (a b c : Nat → Prop) (x : Nat) :
    shared (shared a b) c x ↔ shared a (shared b c) x := by simp [shared,and_assoc]

end Talmud.SharedBoundaries
