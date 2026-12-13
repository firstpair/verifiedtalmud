import VerifiedTalmud.Catalog

namespace Talmud.ConditionalRelease
open Catalog
set_option autoImplicit false

/-! Nedarim 89b:4–90b:4. Eligibility as to timing only.
A single position for Rabbi Natan, the collective Rabbis unnamed. -/
inductive Account where | parallel | late | early
  deriving DecidableEq

def source : Account → Person
  | .parallel => «rav-aha-b-rav-huna»
  | .late | .early => «rav-pappi»

inductive Side where | natan | rabbis
  deriving DecidableEq

def speaker : Side → Option Person
  | .natan => some «rabbi-natan-habavli»
  | .rabbis => none

def nullify (s : Side) (active : Prop) := active ∨ s = .rabbis
def dissolve (a : Account) (s : Side) (active : Prop) :=
  active ∨ a = .early ∨ (a = .parallel ∧ s = .rabbis)

theorem transfer (a : Account) :
    (∀ s active, nullify s active ↔ dissolve a s active) ↔
    source a = «rav-aha-b-rav-huna» := by
  constructor
  · intro h
    have x := h .natan False
    have y := h .rabbis False
    cases a <;> simp [nullify,dissolve,source] at *
  · intro h s active
    cases a <;> simp [source,«rav-pappi»,«rav-aha-b-rav-huna»,dissolve,nullify] at *

theorem safe_time (active : Prop) :
    (∀ a s, dissolve a s active) ↔ active := by
  constructor
  · intro h
    simpa [dissolve] using h .late .rabbis
  · exact fun h _ _ => Or.inl h

theorem equal_reports (a : Account) (s : Side)
    (r : source a = «rav-pappi») :
    (dissolve a s False ↔ dissolve a .rabbis False) := by
  cases a <;> simp [source,«rav-pappi»,«rav-aha-b-rav-huna»,dissolve] at *

/-- A baraita requiring the first request before the contingent one
rules out premature dissolution for at least its own tanna. -/
def compatible (a : Account) := ∃ s, ¬ dissolve a s False

theorem named_order (a : Account) : compatible a ↔ a ≠ .early := by
  constructor
  · rintro ⟨s,h⟩ rfl
    exact h (Or.inr (Or.inl rfl))
  · intro h
    exact ⟨.natan,by simp [dissolve,h]⟩

theorem sole_possible_speaker (a : Account) (s : Side)
    (h : source a = «rav-aha-b-rav-huna») :
    (¬ dissolve a s False) ↔ speaker s = some «rabbi-natan-habavli» := by
  cases a <;> cases s <;>
    simp [dissolve,speaker,source,«rav-pappi»,«rav-aha-b-rav-huna»] at *

theorem surviving_report (a : Account) (h : source a = «rav-pappi») :
    compatible a ↔ ∀ s active, dissolve a s active → active := by
  rw [named_order]
  cases a <;> simp [source,«rav-pappi»,«rav-aha-b-rav-huna»,dissolve] at *
  exact ⟨.natan,False,by simp⟩



end Talmud.ConditionalRelease
