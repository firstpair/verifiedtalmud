import VerifiedTalmud.Catalog

namespace Talmud.AnonymousTeaching
open Catalog
set_option autoImplicit false

/-! Compare proposed tests for anonymous priority.
Assume Rabbi gave the anonymous teaching in each case.
Failure of a sufficient rule does not decide which view wins. -/
def narrow (earlier : Person) (adjacent : Prop) :=
  earlier = «rabi» ∧ ¬ adjacent
def expanded (earlier : Person) (adjacent : Prop) :=
  narrow earlier adjacent ∨ (earlier ≠ «rabi» ∧ ¬ adjacent)

theorem speaker_independent (p : Person) (d : Prop) :
    expanded p d ↔ ¬ d := by
  by_cases h : p = «rabi» <;> simp [expanded,narrow,h]

theorem exact_gain (p : Person) (d : Prop) :
    (expanded p d ∧ ¬ narrow p d) ↔ p ≠ «rabi» ∧ ¬ d := by
  rw [speaker_independent]
  by_cases h : p = «rabi» <;> simp [narrow,h]

theorem adjacent_blocks (d : Prop) :
    (∀ p, ¬ expanded p d) ↔ d := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h «rabi» ((speaker_independent _ _).mpr hn)
  · intro h p e
    exact (speaker_independent _ _).mp e h

theorem no_speaker_test :
    ¬∃ test : Person → Prop, ∀ p d, test p ↔ expanded p d := by
  rintro ⟨test,h⟩
  have a := (h «rabi» False).mpr ((speaker_independent _ _).mpr id)
  exact (speaker_independent _ _).mp ((h «rabi» True).mp a) trivial

end Talmud.AnonymousTeaching
