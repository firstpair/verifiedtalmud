import VerifiedTalmud.Catalog

namespace Talmud.JudgmentTime
open Catalog

/- SOURCE: Jerusalem Rosh Hashanah 1:3:3–4. Crispus in the name of
Johanan on the three ledgers, Hananiah's question about foreknowledge,
Simon in the name of Joshua ben Levi on judging the present state.
MODELING: A report of a teaching, not a claim about actual persons or
divine action. Keep an initial inscription distinct from a later one.
Boolean outcomes merely distinguish the two final ledgers. -/

inductive Class where | just | intermediate | wicked deriving DecidableEq

def early : Class → Option Bool
  | .just => some true
  | .wicked => some false
  | .intermediate => none

def later (c : Class) (repents : Bool) := (early c).getD repents

def record (via source : Person) (c : Class) (repents final : Bool) :=
  via = «rebbi-crispus» ∧ source = «rabbi-yochanan-b-napacha» ∧ final = later c repents

theorem pivotal (c : Class) :
    (∃ result, record «rebbi-crispus» «rabbi-yochanan-b-napacha» c true result ∧
      ¬ record «rebbi-crispus» «rabbi-yochanan-b-napacha» c false result) ↔
    c = .intermediate := by
  cases c <;> simp [record,later,early]

theorem fixedResult (c : Class) (result : Bool) :
    (∀ r, record «rebbi-crispus» «rabbi-yochanan-b-napacha» c r result) ↔
      early c = some result := by
  cases c <;> cases result <;> simp [record,later,early]

theorem recoverClass (a b : Class) :
    (∀ r v, record «rebbi-crispus» «rabbi-yochanan-b-napacha» a r v ↔
      record «rebbi-crispus» «rabbi-yochanan-b-napacha» b r v) ↔ a = b := by
  constructor
  · intro h
    have x := h false true
    have y := h true true
    cases a <;> cases b <;> simp_all [record,later,early]
  · rintro rfl _ _
    rfl

-- Use a future input even when it is perfectly available to an observer.
variable {State Result : Type}

def present (via teacher : Person) (f : State → Bool → Result) :=
  via = «rabbi-simon» ∧ teacher = «rabbi-yehoshua-b-levi» ∧
  ∀ s a b, f s a = f s b

theorem factor (f : State → Bool → Result) :
    present «rabbi-simon» «rabbi-yehoshua-b-levi» f ↔
      ∃ g : State → Result, ∀ s b, f s b = g s := by
  constructor
  · intro h
    exact ⟨fun s => f s false,fun s b => h.2.2 s b false⟩
  · rintro ⟨g,h⟩
    exact ⟨rfl,rfl,fun s a b => (h s a).trans (h s b).symm⟩

def foresight (asker : Person) (knows : State → Bool → Bool) :=
  asker = «rebbi-hananiah-the-colleague-of-the-rabbis» ∧ ∀ s b, knows s b = b

theorem compatible (g : State → Result) :
    ∃ knows : State → Bool → Bool, foresight «rebbi-hananiah-the-colleague-of-the-rabbis» knows ∧
      present «rabbi-simon» «rabbi-yehoshua-b-levi» (fun s b => (fun _ => g s) (knows s b)) := by
  exact ⟨fun _ b => b,⟨rfl,fun _ _ => rfl⟩,rfl,rfl,fun _ _ _ => rfl⟩

theorem decidingByPrediction (knows : State → Bool → Bool)
    (h : foresight «rebbi-hananiah-the-colleague-of-the-rabbis» knows) (s : State) :
    ¬ present «rabbi-simon» «rabbi-yehoshua-b-levi» knows := by
  intro k
  have e := k.2.2 s true false
  simp [h.2] at e

theorem laterIsDifferent :
    present «rabbi-simon» «rabbi-yehoshua-b-levi» (fun c _ => early c) ∧
      ¬ present «rabbi-simon» «rabbi-yehoshua-b-levi» later := by
  exact ⟨⟨rfl,rfl,fun _ _ _ => rfl⟩,fun h => Bool.noConfusion (h.2.2 .intermediate true false)⟩

end Talmud.JudgmentTime
