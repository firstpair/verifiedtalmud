import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 17a:3-5. Ashi reconciles Rav’s five and seven for a group of three by counting space free of equipment.
MODEL: Assume a valid temporary enclosure in whole beit se’a and compare only the empty-space restriction.
-/
namespace Talmud.EnclosureSlack
open Catalog

def usable (v : Person) (need size : Nat) :=
  v=«rav-ashi» ∧ need≤size ∧ size-need<2

theorem critical (n s : Nat) (h : n+1≤s) :
    ¬usable «rav-ashi» n s ∧ usable «rav-ashi» (n+1) s ↔ s=n+2 := by
  simp [usable]; omega

theorem commonSize (a b : Nat) (h : a≤b) :
    (∃ s, usable «rav-ashi» a s ∧ usable «rav-ashi» b s) ↔ b≤a+1 := by
  constructor
  · rintro ⟨s,k,l⟩; unfold usable at *; omega
  · intro k; exact ⟨b,by simp [usable]; omega⟩

end Talmud.EnclosureSlack
