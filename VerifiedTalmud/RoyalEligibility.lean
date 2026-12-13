import VerifiedTalmud.Catalog

namespace Talmud.RoyalEligibility
open Catalog
set_option autoImplicit false

/-! Horayot 2:6:1–3. Consider only the prince in the Mishnah
and distinguish case-by-case eligibility from the group test.
A positive result concerns the class of obligation alone. -/
inductive Case where | testimony | utterance | sanctuary
  deriving DecidableEq

inductive Position where | grouped | separate
def author : Position → Person
  | .grouped => «rabbi-yose-hagelili»
  | .separate => «rabbi-akiva»

def eligible (v : Position) (status : Case → Prop) (c : Case) :=
  match v with
  | .grouped => ∀ x, status x
  | .separate => status c

def prince (c : Case) := c ≠ .testimony

theorem princely_disagreement (v w : Position)
    (a : author v = «rabbi-yose-hagelili») (b : author w = «rabbi-akiva») (c : Case) :
    (eligible w prince c ∧ ¬ eligible v prince c) ↔ c = .utterance ∨ c = .sanctuary := by
  have h : ¬ ∀ x, prince x := fun k => k .testimony rfl
  cases v <;> cases w <;> simp [author,«rabbi-yose-hagelili»,«rabbi-akiva»] at a b
  simp [eligible,h]
  cases c <;> simp [prince]

theorem cannot_infer_group (s : Case → Prop) :
    (∀ c, eligible .grouped s c ↔ eligible .separate s c) ↔
    ((∀ c, s c) ∨ (∀ c, ¬ s c)) := by
  constructor
  · intro h
    by_cases all : ∀ c, s c
    · exact Or.inl all
    · exact Or.inr (fun c k => all ((h c).mpr k))
  · unfold eligible
    grind

theorem counterexample (s : Case → Prop) (t : ¬ s .testimony) (p : s .sanctuary) :
    eligible .separate s .sanctuary ∧ ¬ eligible .grouped s .sanctuary := by
  exact ⟨p,fun all => t (all .testimony)⟩

theorem cannot_identify_by_testimony (v : Position) :
    ¬ eligible v prince .testimony := by
  cases v
  · exact fun k => k .testimony rfl
  · exact fun k => k rfl

theorem discriminating_case (c : Case) :
    (∀ v w, (eligible v prince c ↔ eligible w prince c) → author v = author w) ↔
      c ≠ .testimony := by
  constructor
  · intro h r
    subst c
    have a := h .grouped .separate
    simp [cannot_identify_by_testimony,author,«rabbi-akiva»,«rabbi-yose-hagelili»] at a
  · intro h v w k
    have a : ¬ ∀ x, prince x := fun t => t .testimony rfl
    have b : prince c := h
    cases v <;> cases w <;> simp [eligible,a,b] at *

end Talmud.RoyalEligibility
