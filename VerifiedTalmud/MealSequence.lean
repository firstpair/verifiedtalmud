import VerifiedTalmud.Catalog

namespace Talmud.MealSequence
open Catalog
set_option autoImplicit false

/-! Chullin 105a:6–9. Distinguish direction of transition,
meat remaining between teeth, and two personal waiting practices.
No fixed interval is assigned to the next meal. -/
inductive Transition where | toCheese | toMeat
  deriving DecidableEq

def immediate (t : Transition) := t = .toMeat

/-- The apparent question to Rabbi Yoḥanan is checked against
Rav Ḥisda's rule before the Gemara reverses its direction. -/
theorem repair :
    ¬ ∃ decision : Prop, ∀ t, decision ↔ immediate t := by
  rintro ⟨decision,h⟩
  exact (by decide : Transition.toCheese ≠ .toMeat) ((h .toCheese).mp ((h .toMeat).mpr rfl))

inductive Custom where | nextMeal | tomorrow
  deriving DecidableEq

def subject : Custom → Option Person
  | .nextMeal => some «mar-ukva»
  | .tomorrow => none

def clears (v : Custom) (newMeal remainder : Prop) (elapsed day : Nat) :=
  ¬ remainder ∧ (if v = .nextMeal then newMeal else day ≤ elapsed)

/-- MODELING: any meal after a full day counts as another meal. -/
theorem comparison (v : Custom) (h : subject v = some «mar-ukva»)
    (m r : Prop) (e d : Nat) (next : d ≤ e → m) :
    (¬ (clears v m r e d ↔ clears .tomorrow m r e d)) ↔
       m ∧ ¬ r ∧ e < d := by
  cases v <;> simp [subject,clears] at *
  grind

theorem remnant_decisive (v : Custom) (m : Prop) (e d : Nat) :
    (¬ (clears v m False e d ↔ clears v m True e d)) ↔
    (if v = .nextMeal then m else d ≤ e) := by
  simp [clears]

theorem time_alone (v : Custom) (h : subject v = some «mar-ukva»)
    (d : Nat) (day : 1 < d) :
    ¬ ∃ wait : Nat, ∀ (m : Prop) (e : Nat), (d ≤ e → m) →
      (wait ≤ e ↔ clears v m False e d) := by
  rintro ⟨w,k⟩
  have a := k True 1 (by simp)
  have b := k False 1 (by omega)
  cases v <;> simp [subject,clears] at *
  omega

theorem transition_time (v : Custom) (h : subject v = some «mar-ukva»)
    (m r : Prop) (e d : Nat) (noResidue : ¬ r) (next : d ≤ e → m) :
    (clears v m r e d ∧ clears .tomorrow m r e d) ↔ d ≤ e := by
  cases v <;> simp [subject,clears,noResidue] at *
  exact next

/-- Two different obstacles. Keep the questioner in the residue
dialogue distinct from the authority who answers him. -/
inductive Test where | waiting | residue

def interlocutors : Test → Option Person × Person
  | .waiting => (none,«rabbi-yochanan-b-napacha»)
  | .residue => (some «rav-aha-b-yosef»,«rav-chisda»)

def clearsTest (q : Test) (t : Transition) (left : Prop) :=
  match q with
  | .waiting => immediate t
  | .residue => ¬ left

theorem removing_meat_insufficient (q : Test)
    (h : interlocutors q = (some «rav-aha-b-yosef»,«rav-chisda»)) (t : Transition) :
    (clearsTest q t False ∧ ¬ clearsTest .waiting t False) ↔ t = .toCheese := by
  cases q <;> cases t <;> simp [interlocutors,clearsTest,immediate] at *

end Talmud.MealSequence
