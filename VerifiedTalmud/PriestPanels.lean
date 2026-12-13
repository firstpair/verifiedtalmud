import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:1:1–2.
MODEL: Compare court sizes and the effect of departure from office.
Distinguish a hypothetical removal from Eleazar's preservation rule.
Eligible judges and independent cases are counting assumptions.
-/

namespace Talmud.PriestPanels
open Catalog

def adequate (reporter authority : Person) (n : Nat) :=
  reporter = «rebbi-hanina-the-scribe» ∧ authority = «rabbi-shimon-b-lakish» ∧ 3 ≤ n

theorem difference (n : Nat) :
    (adequate «rebbi-hanina-the-scribe» «rabbi-shimon-b-lakish» n ∧ ¬ 23 ≤ n) ↔
    3 ≤ n ∧ n ≤ 22 := by
  simp [adequate]
  omega

theorem largerShortfall (n : Nat)
    (h : adequate «rebbi-hanina-the-scribe» «rabbi-shimon-b-lakish» n) :
    23-n ≤ 20 ∧ (23-n = 20 ↔ n = 3) := by
  unfold adequate at h
  omega

theorem samePanel (n : Nat) :
    (adequate «rebbi-hanina-the-scribe» «rabbi-shimon-b-lakish» n ∧
     ¬ adequate «rebbi-hanina-the-scribe» «rabbi-shimon-b-lakish» (n-1)) ↔
    n = 3 := by
  simp [adequate]
  omega

def retained (teacher : Person) (officeBefore officeAfter : Bool) :=
  teacher = «rabbi-elazar-b-pedat» ∧ (officeBefore = true → officeAfter = true)

theorem independentFacts (before after : Bool) (h : before = true)
    (r : retained «rabbi-elazar-b-pedat» before after) :
    (after = false → False) ∧
    (∃ n, adequate «rebbi-hanina-the-scribe» «rabbi-shimon-b-lakish» n ∧ n < 23) := by
  exact ⟨fun e => Bool.false_ne_true (e.symm.trans (r.2 h)),⟨3,by simp [adequate]⟩⟩

def special (priest : Bool) (act exitTime : Nat) := priest = true ∨ act < exitTime

theorem departure (a e : Nat) :
    (special true a e ∧ ¬ special false a e) ↔ e ≤ a := by
  simp [special]

end Talmud.PriestPanels
