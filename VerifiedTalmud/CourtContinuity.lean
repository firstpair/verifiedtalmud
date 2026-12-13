import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 2:3:1–3.
MODEL: Only the reported comparison between one loss in the court
and one in the population. Test substitution of one liability condition for
another, keeping unmentioned requirements fixed.
-/

namespace Talmud.CourtContinuity
open Catalog

abbrev survives (teacher : Person) (judgeLost : Bool) :=
  teacher = «rabbi-meir» ∧ judgeLost = false

theorem countNotEnough (court population : Nat) (hc : 0 < court) (hp : 0 < population) :
    ¬ ∃ rule : Nat → Prop,
      (rule (court-1+population) ↔ survives «rabbi-meir» true) ∧
      (rule (court+(population-1)) ↔ survives «rabbi-meir» false) := by
  rintro ⟨p,e,f⟩
  have eq : court-1+population = court+(population-1) := by omega
  rw [eq] at e
  exact Bool.false_ne_true (e.mp (f.mpr (by decide))).2.symm

theorem necessaryDistinction {α : Type} (input : Bool → α) (test : α → Prop)
    (h : ∀ j, test (input j) ↔ survives «rabbi-meir» j) :
    input false ≠ input true := by
  intro eq
  have k := (h false).mpr (by decide)
  rw [eq] at k
  exact Bool.false_ne_true ((h true).mp k).2.symm

def dependence (other self : Prop) := other → self

def objection (proponent : Person) (other self : Prop) :=
  proponent = «rabbi-meir» ∧ ¬ dependence other self

theorem rejectedInference (other self : Prop) :
    objection «rabbi-meir» other self ↔ other ∧ ¬ self := by
  simp [objection,dependence]

abbrev trigger (teacher : Person) (action ruling : Bool) :=
  action = true ∧ (teacher = «rabi» ∨ ruling = true)

theorem actionAlone (a r : Bool) :
    (trigger «rabi» a r ∧ ¬ (a = true ∧ r = true)) ↔
    a = true ∧ r = false := by
  cases a <;> cases r <;> decide

end Talmud.CourtContinuity
