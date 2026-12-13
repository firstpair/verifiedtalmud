import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 9a:6. Rav Ashi joins two narrow beams across the open doorway.
MODEL: Use tenths of a handbreadth and require a combined span of four in the open case. The shut door blocks joining.
-/
namespace Talmud.DoorBeamGap
open Catalog

def joins (v : Person) (a b g : Nat) (shut : Prop) :=
  v=«rav-ashi» ∧ a<40 ∧ b<40 ∧ g<30 ∧ 40≤a+b+g ∧ ¬shut

theorem possibleGap (a b : Nat) :
    (∃ g, joins «rav-ashi» a b g False) ↔ a<40 ∧ b<40 ∧ 11≤a+b := by
  constructor
  · rintro ⟨g,h⟩; unfold joins at h; omega
  · intro h; exact ⟨29,rfl,h.1,h.2.1,by decide,by omega,id⟩

theorem forcedGap (a b g : Nat) (s : Prop) (h : joins «rav-ashi» a b g s) (k : a+b≤11) :
    g=29 ∧ ¬s ∧ ¬joins «rav-ashi» a b (g+1) s := by
  simp [joins] at *; grind

end Talmud.DoorBeamGap
