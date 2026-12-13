import VerifiedTalmud.Catalog

namespace Talmud.CombinedLeniency
open Catalog
set_option autoImplicit false

/-! Niddah 1:4:6. Count separate votes on separate questions.
The number of Sages opposing an individual is not supplied.
Do not assign both votes to one side of a single contest. -/
inductive Case where | first | second
  deriving DecidableEq

def favors (p : Person) (c : Case) :=
  p = «rabi» ∨ (p = «rabbi-meir» ∧ c = .first) ∨
  (p = «rabbi-yose-b-chalafta» ∧ c = .second)

def carries (left right : Person) (c : Case) :=
  (favors left c ∧ favors right c) ∨
  (favors «rabi» c ∧ (favors left c ∨ favors right c))

theorem two_coalitions :
    (∀ c, carries «rabbi-meir» «rabbi-yose-b-chalafta» c) ∧
    ¬ ∃ p, (p = «rabbi-meir» ∨ p = «rabbi-yose-b-chalafta») ∧ ∀ c, favors p c := by
  constructor
  · intro c
    cases c <;> simp [carries,favors]
  · rintro ⟨p,h,k⟩
    have x := k .first
    have y := k .second
    rcases h with rfl | rfl <;> simp [favors,«rabi»,«rabbi-meir»,«rabbi-yose-b-chalafta»] at *

theorem necessary_ally (p : Person) (h : p = «rabbi-meir» ∨ p = «rabbi-yose-b-chalafta»)
    (c : Case) :
    (favors p c ∧ favors «rabi» c) ↔
      (p = «rabbi-meir» ∧ c = .first) ∨ (p = «rabbi-yose-b-chalafta» ∧ c = .second) := by
  rcases h with rfl | rfl <;> simp [favors,«rabi»,«rabbi-meir»,«rabbi-yose-b-chalafta»]

theorem one_joining (support oppose : Nat) :
    (support ≤ oppose ∧ oppose < support + 1) ↔ support = oppose := by
  omega

theorem collective (opponents : Nat) (plural : 2 ≤ opponents) :
    ¬ (opponents < 1 + 1) ∧
    (∀ k : Nat, opponents < 1 + k ↔ opponents ≤ k) := by
  exact ⟨by omega, fun k => by omega⟩

/-- One-off permission as evidence for a general rule. -/
def accepts (general emergency : Prop) := general ∨ emergency

theorem exceptional_case (special : Prop) :
    (∀ general, accepts general special → general) ↔ ¬ special := by
  constructor
  · exact fun h x => h False (Or.inr x)
  · exact fun h _ p => Or.resolve_right p h

theorem independent_defects (credible ordinary : Prop) :
    (∀ general, (credible → accepts general (¬ ordinary)) → general) ↔
    credible ∧ ordinary := by
  constructor
  · intro h
    have k := h False
    unfold accepts at k
    grind
  · rintro ⟨c,o⟩ _ h
    exact Or.resolve_right (h c) (by simpa using o)

end Talmud.CombinedLeniency
