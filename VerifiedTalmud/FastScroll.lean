import VerifiedTalmud.Catalog

namespace Talmud.FastScroll
open Catalog
set_option autoImplicit false

/-! A local reading of a name does not identify a patronymic.
The other occasion is a feature of the report, independent of the identity of Avin/Avun. -/
inductive Passage where | megillah | taanit | nedarim deriving DecidableEq
def newYear : Passage → Person
  | .megillah => «rabbi-yochanan-b-napacha»
  | _ => «rabbi-yonatan»
def friday : Passage → Bool
  | .nedarim => false
  | _ => true

theorem friday_ambiguous :
    ∃ a b, friday a = true ∧ friday b = true ∧
      newYear a = «rabbi-yochanan-b-napacha» ∧ newYear b = «rabbi-yonatan» :=
  ⟨.megillah,.taanit,rfl,rfl,rfl,rfl⟩

theorem occasion_disambiguates (w : Passage) :
    (newYear w = «rabbi-yonatan» ∧ friday w = true) ↔ w = .taanit := by
  cases w <;> decide

theorem recover_passage (a b : Passage) :
    a = b ↔ newYear a = newYear b ∧ friday a = friday b := by
  cases a <;> cases b <;> decide

def reported (n : Nat) := n = 300 ∨ n = 900
def allocation (free hits n : Nat) := hits ≤ n ∧ n - hits ≤ free

theorem forced_hits (n free lower : Nat) :
    (∀ hits, allocation free hits n → lower ≤ hits) ↔ lower ≤ n - free := by
  constructor
  · intro h
    exact h (n-free) (by unfold allocation; omega)
  · unfold allocation
    intro h hits hh
    omega

theorem either_report (free : Nat) :
    (∀ n, reported n → ∀ hits, allocation free hits n → 0 < hits) ↔ free < 300 := by
  unfold reported allocation
  constructor
  · intro h
    have e := h 300 (Or.inl rfl) 0
    omega
  · intros
    omega

theorem distinguishing_range (free : Nat) :
    (allocation free 0 300 ∧ ¬ allocation free 0 900) ↔ 300 ≤ free ∧ free < 900 := by
  unfold allocation
  omega

end Talmud.FastScroll
