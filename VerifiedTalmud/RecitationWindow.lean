import VerifiedTalmud.Catalog

namespace Talmud.RecitationWindow
open Catalog
set_option autoImplicit false

/-! SOURCE Makkot 18b:6–8. Restrict to fruit originally eligible
for recitation. Dates are abstract slots up to the last eligible slot.
The alternate transmission starting at 18b:9 is not merged here. -/
def fit (via authority : Person) (placed read : Prop) (last now : Nat) :=
  via = «rabbi-elazar-b-pedat» ∧ authority = «rabbi-oshaya» ∧
    placed ∧ (read ∨ now ≤ last)

theorem omission (placed : Prop) (last now : Nat) :
    (fit «rabbi-elazar-b-pedat» «rabbi-oshaya» placed True last now ∧
      ¬fit «rabbi-elazar-b-pedat» «rabbi-oshaya» placed False last now) ↔
      placed ∧ last < now := by
  simp [fit]
  grind

theorem lost_window (last start wait : Nat) (h : start ≤ last) :
    fit «rabbi-elazar-b-pedat» «rabbi-oshaya» True False last (start+wait) ↔
    wait ≤ last-start := by
  simp [fit]
  omega

theorem nonmonotone_placement (last : Nat) :
    ∃ early late, early < late ∧
      fit «rabbi-elazar-b-pedat» «rabbi-oshaya» True False last early ∧
      ¬fit «rabbi-elazar-b-pedat» «rabbi-oshaya» True False last late :=
  ⟨last,last+1,by simp [fit]⟩

theorem uniform_criterion_impossible (last : Nat) :
    ¬∃ f : Prop → Prop → Prop, ∀ placed read now,
      (f placed read ↔ fit «rabbi-elazar-b-pedat» «rabbi-oshaya» placed read last now) := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,_,x,y⟩ := nonmonotone_placement last
  exact y ((h _ _ b).mp ((h _ _ a).mpr x))

theorem recover_cutoff (last early late : Nat) :
    (fit «rabbi-elazar-b-pedat» «rabbi-oshaya» True False last early ∧
      ¬fit «rabbi-elazar-b-pedat» «rabbi-oshaya» True False last late) ↔
      early ≤ last ∧ last < late := by
  simp [fit]

theorem consecutive_checks (last early : Nat) (p q : Prop)
    (a : fit «rabbi-elazar-b-pedat» «rabbi-oshaya» p False last early)
    (b : ¬fit «rabbi-elazar-b-pedat» «rabbi-oshaya» q False last (early+1)) :
    early = last ∨ (p ∧ ¬q) := by
  simp [fit] at a b
  grind

end Talmud.RecitationWindow
