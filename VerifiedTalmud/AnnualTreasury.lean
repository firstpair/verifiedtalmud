import VerifiedTalmud.Catalog

namespace Talmud.AnnualTreasury
open Catalog
set_option autoImplicit false

/-! Source month for each month's new annual fund. This is not
a calendar of physical withdrawals from the treasury. -/
inductive Form where | ending | complete

def voice : Form → Person
  | .ending => «rebbi-tebi»
  | .complete => «rabbi-yonah»

def oneSource (f : Nat → Nat) := ∀ i, f i = f 0
def anchor (f : Nat → Nat) := f 0 = 0
def force (a : Form) (f : Nat → Nat) :=
  anchor f ∧ (a = .complete → oneSource f)

theorem complete_rule (a : Form) (h : voice a = «rabbi-yonah») (f : Nat → Nat) :
    force a f ↔ ∀ i, f i = 0 := by
  have ha : a = .complete := by
    cases a
    · exact False.elim ((by decide : «rebbi-tebi» ≠ «rabbi-yonah») h)
    · rfl
  subst a
  constructor
  · exact fun k i => (k.2 rfl i).trans k.1
  · exact fun k => ⟨k 0,fun _ i => (k i).trans (k 0).symm⟩

theorem monthly_counterexample (a : Form) :
    force a (fun i => i) ↔ voice a = «rebbi-tebi» := by
  cases a
  · exact iff_of_true ⟨rfl,by simp⟩ rfl
  · constructor
    · exact fun h => False.elim (Nat.one_ne_zero (h.2 rfl 1))
    · intro h
      exact False.elim ((by decide : «rabbi-yonah» ≠ «rebbi-tebi») h)

theorem other_month (n : Nat) (hn : n ≠ 0) :
    oneSource (fun _ => n) ∧ ¬ force .complete (fun _ => n) :=
  ⟨fun _ => rfl,fun h => hn h.1⟩

theorem distinct (f : Nat → Nat) :
    force .ending f ∧ ¬force .complete f ↔
    anchor f ∧ ∃ i, f i ≠ 0 := by
  rw [complete_rule .complete rfl]
  simp [force]

end Talmud.AnnualTreasury
