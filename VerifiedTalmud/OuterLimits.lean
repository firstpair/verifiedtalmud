import VerifiedTalmud.Catalog

namespace Talmud.OuterLimits
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 6:1:5.
MODELING: Compare two reported landmarks on a common depth scale with inclusive endpoints. No ranking of those landmarks assumed. -/

def john (p : Person) (depth : Nat) (visible : Nat) := p=«rabbi-yochanan-b-napacha» ∧ depth≤visible

def lakish (p : Person) (depth : Nat) (teeth : Nat) := p=«rabbi-shimon-b-lakish» ∧ depth≤teeth

theorem possibleWitness (visible : Nat) (teeth : Nat) : (∃ d : Nat, john «rabbi-yochanan-b-napacha» d visible ∧ ¬lakish «rabbi-shimon-b-lakish» d teeth) ↔ teeth<visible := by
  unfold john lakish
  constructor
  · rintro ⟨d,⟨_,hd⟩,hh⟩; simp at hh; omega
  · intro h; exact ⟨visible, by simp, by simp; omega⟩

theorem exclusiveRange (depth : Nat) (visible : Nat) (teeth : Nat) : ¬(john «rabbi-yochanan-b-napacha» depth visible ↔ lakish «rabbi-shimon-b-lakish» depth teeth) ↔ (teeth<depth ∧ depth≤visible) ∨ (visible<depth ∧ depth≤teeth) := by
  unfold john lakish at *
  grind

end Talmud.OuterLimits
