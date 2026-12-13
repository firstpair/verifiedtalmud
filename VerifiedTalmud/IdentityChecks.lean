import VerifiedTalmud.Catalog

namespace Talmud.IdentityChecks
open Catalog
set_option autoImplicit false

/-! Yevamot 106a:15–17. SOURCE: Both ḥalitza and refusal.
Separate recognition at the act from recognition by the writers.
Assume a document is issued only for a witnessed act. -/

inductive Policy where | deferred | prior
  deriving DecidableEq

def report : Policy → Person × Option Person
  | .deferred => («rav-huna»,some «rav-sechorah»)
  | .prior => («rava»,none)

def conducts (v : Policy) (recognized : Prop) := v = .deferred ∨ recognized

def writes (v : Policy) (recognized : Prop) := v = .prior ∨ recognized

def certificate (court writers : Policy) (a b : Prop) :=
  conducts court a ∧ writes writers b

theorem no_unchecked_issue (v : Policy) (a b : Prop) :
    certificate v v a b → a ∨ b := by
  cases v <;> simp [certificate,conducts,writes] <;> grind

theorem mixed_practice (court writers : Policy) :
    (∃ a b, certificate court writers a b ∧ ¬ a ∧ ¬ b) ↔
      report court = («rav-huna»,some «rav-sechorah») ∧ report writers = («rava»,none) := by
  cases court <;> cases writers <;> simp [certificate,conducts,writes,report]
  · grind
  · exact ⟨False,by simp⟩
  · grind
  · grind

theorem converse_mix (court writers : Policy)
    (h : report court = («rava»,none))
    (k : report writers = («rav-huna»,some «rav-sechorah»)) (a b : Prop) :
    certificate court writers a b ↔ a ∧ b := by
  cases court <;> cases writers <;> simp [report,certificate,conducts,writes] at *

theorem survives_either (a b : Prop) :
    (∀ v, certificate v v a b) ↔ a ∧ b := by
  constructor
  · intro h
    have x := h .prior
    have y := h .deferred
    simp [certificate,conducts,writes] at *
    exact ⟨x,y⟩
  · exact fun h _ => ⟨Or.inr h.1,Or.inr h.2⟩

theorem no_single_stricter (v w : Policy)
    (h : report v = («rav-huna»,some «rav-sechorah»))
    (k : report w = («rava»,none)) :
    ¬ (∀ a b, certificate v v a b → certificate w w a b) ∧
    ¬ (∀ a b, certificate w w a b → certificate v v a b) := by
  cases v <;> cases w <;> simp [report] at h k
  exact ⟨fun r => ((r False True (by simp [certificate,conducts,writes])).1).resolve_left
    (by decide),fun r => ((r True False (by simp [certificate,conducts,writes])).2).resolve_left
    (by decide)⟩

end Talmud.IdentityChecks
