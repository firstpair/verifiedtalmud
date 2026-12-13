import VerifiedTalmud.Person

/-!
# Chametz on the fourteenth of Nisan, Mishnah Pesachim 1:4–5

SOURCE: 1:4 contrasts the eating deadlines of Rabbi Meir and Rabbi Yehuda.
In 1:5 Rabbi Yehuda describes the public signal of two disqualified loaves
from a thanksgiving offering. Rabban Gamliel distinguishes ordinary food
from terumah. We omit how hours were measured, who could eat terumah,
and any separate restrictions on benefit from chametz.
-/

namespace Talmud.Pesachim

/-- MODELING: elapsed ticks from the start of the day through the instant
the sixth hour begins. Each seasonal hour has the same positive length. -/
structure Moment where
  hour : Nat
  elapsed : Nat
  positive : 0 < hour
  inRange : elapsed ≤ 5 * hour

def fifth (m : Moment) : Prop := 4 * m.hour ≤ m.elapsed ∧ m.elapsed < 5 * m.hour

inductive Food
  | ordinary | terumah
  deriving DecidableEq, Repr

inductive Rule
  | four | five | splitByFood
  deriving DecidableEq, Repr

def speaker : Rule → Person
  | .four => .yehuda
  | .five => .meir
  | .splitByFood => .gamliel

/-- DISPUTE: the undifferentiated rules of 1:4 are compared on both foods. -/
def hours : Rule → Food → Nat
  | .four, _ => 4
  | .five, _ => 5
  | .splitByFood, .ordinary => 4
  | .splitByFood, .terumah => 5

inductive Action
  | mayEat | wait | beginBurning
  deriving DecidableEq, Repr

/-- MODELING: the gap between eating and burning is modeled as waiting.
Only Rabbi Yehuda explicitly describes this state. -/
def action (r : Rule) (f : Food) (m : Moment) : Action :=
  if m.elapsed < 5 * m.hour then
    if m.elapsed < hours r f * m.hour then .mayEat else .wait
  else .beginBurning

theorem burning_iff (r : Rule) (f : Food) (m : Moment) :
    action r f m = .beginBurning ↔ m.elapsed = 5 * m.hour := by
  have := m.inRange
  unfold action
  split
  · split <;> simp <;> omega
  · simp; omega

theorem disagreement_iff (f : Food) (m : Moment) :
    action .four f m ≠ action .five f m ↔ fifth m := by
  unfold action fifth
  split
  · split <;> split <;> simp_all [hours] <;> omega
  · simp_all

/-- The food-dependent view combines the two earlier rules. -/
theorem split_agreements (m : Moment) :
    action .splitByFood .ordinary m = action .four .ordinary m ∧
    action .splitByFood .terumah m = action .five .terumah m :=
  ⟨rfl, rfl⟩

theorem food_matters_iff (r : Rule) (m : Moment) :
    action r .ordinary m ≠ action r .terumah m ↔
      speaker r = .gamliel ∧ fifth m := by
  cases r
  · exact iff_of_false (fun h => h rfl) (fun h => by have := h.1; contradiction)
  · exact iff_of_false (fun h => h rfl) (fun h => by have := h.1; contradiction)
  · exact ⟨fun h => ⟨rfl, (disagreement_iff .ordinary m).mp h⟩,
      fun h => (disagreement_iff .ordinary m).mpr h.2⟩

inductive Loaves
  | two | one | none
  deriving DecidableEq, Repr

/-- SOURCE: in 1:5 the signal concerns the number of loaves still visible. -/
def readSignal : Loaves → Action
  | .two => .mayEat
  | .one => .wait
  | .none => .beginBurning

/-- MODELING: align the two removals with the changes of hour in 1:4.
The description of the signal in 1:5 does not restate those times. -/
def display (m : Moment) : Loaves :=
  if m.elapsed < 4 * m.hour then .two
  else if m.elapsed < 5 * m.hour then .one else .none

theorem signal_matches_yehuda (f : Food) (m : Moment) :
    readSignal (display m) = action .four f m := by
  unfold display action
  split <;> split <;> try split
  all_goals first | rfl | (simp_all [hours] <;> omega)

theorem signal_unique (l : Loaves) (f : Food) (m : Moment) :
    readSignal l = action .four f m ↔ l = display m := by
  rw [← signal_matches_yehuda]
  cases l <;> cases display m <;> decide

def firstRemoval (u : Nat) (h : 0 < u) : Moment := ⟨u, 4*u, h, by omega⟩
def secondRemoval (u : Nat) (h : 0 < u) : Moment := ⟨u, 5*u, h, Nat.le_refl _⟩

theorem removal_boundaries (u : Nat) (h : 0 < u) :
    display (firstRemoval u h) = .one ∧
    display (secondRemoval u h) = .none := by
  unfold display
  constructor <;> split <;> try split
  all_goals first | rfl | (simp_all [firstRemoval, secondRemoval] <;> omega)

end Talmud.Pesachim
