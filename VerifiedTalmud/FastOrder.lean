import VerifiedTalmud.Catalog

/-!
Jerusalem Talmud Taanit 4:5:4–6 and Rosh Hashanah 18b:4–8.
SOURCE: distinguish the narrative about the first siege from the
later arrival of news. The date of the fourth fast differs between
the texts. The dates modeled are those of the two expositions.
The Yerushalmi's quotation about the news has a month variant.
We use the explicit identification of the fast as 5 Tevet.
-/
namespace Talmud.FastOrder
open Catalog

inductive Text | bavli | yerushalmi deriving DecidableEq
inductive Fast | fourth | fifth | seventh | tenth deriving DecidableEq
open Fast

inductive Event
  | siege | breach | temple | loss (p : Person) | report (prophet : Person)
  deriving DecidableEq

def month : Fast → Nat
  | fourth => 4 | fifth => 5 | seventh => 7 | tenth => 10

def day (text : Text) (speaker : Person) : Fast → Nat
  | fourth => if text = .bavli then 9 else 17
  | fifth => 9
  | seventh => 3
  | tenth => if speaker = Person.akiva then 10 else 5

def event (speaker : Person) : Fast → Event
  | fourth => .breach
  | fifth => .temple
  | seventh => .loss gedaliah
  | tenth => if speaker = Person.akiva then .siege else .report ezekiel

def supports (p : Person) := p = Person.akiva ∨ p = «shimon-bar-yochai»

theorem dates_across_texts (p : Person) (hp : supports p) (f : Fast) :
    day .bavli p f ≠ day .yerushalmi p f ↔ f = fourth := by
  rcases hp with rfl | rfl <;> cases f <;> decide

theorem dates_across_teachers (w : Text) (f : Fast) :
    day w Person.akiva f ≠ day w «shimon-bar-yochai» f ↔ f = tenth := by
  cases f <;> cases w <;> decide

theorem same_middle (f : Fast) :
    day .bavli Person.akiva f = day .yerushalmi «shimon-bar-yochai» f ↔
    f = fifth ∨ f = seventh := by
  cases f <;> decide

theorem gedaliah_date (f : Fast) (p : Person) (w : Text) :
    event p f = .loss gedaliah ↔ month f = 7 ∧ day w p f = 3 := by
  cases f <;> simp [event,month,day]
  split <;> simp

theorem fifth_of_tevet (f : Fast) (p : Person) (hp : supports p) (w : Text) :
    event p f = .report ezekiel ↔
    p = «shimon-bar-yochai» ∧ month f = 10 ∧ day w p f = 5 := by
  rcases hp with rfl | rfl <;> cases f <;> cases w <;> decide

theorem day_number_ambiguous (p : Person) :
    fourth ≠ fifth ∧ day .bavli p fourth = day .bavli p fifth ∧
    day .yerushalmi p fourth ≠ day .yerushalmi p fifth := by
  simp [day]

/- MODELING: the only chronological inputs are the strict inequalities
   in this reading. No year lengths, absolute dates or durations. -/
structure Timeline where
  atEvent : Event → Nat
  siegeFirst : atEvent .siege < atEvent .breach
  followed : atEvent .breach < atEvent .temple
  later : atEvent .temple < atEvent (.loss gedaliah)
  last : atEvent (.loss gedaliah) < atEvent (.report ezekiel)

def increasing (t : Timeline) (p : Person) :=
  ∀ f g, month f < month g → t.atEvent (event p f) < t.atEvent (event p g)

theorem akiva_inversions (t : Timeline) (f g : Fast) (h : month f < month g) :
    t.atEvent (event Person.akiva g) < t.atEvent (event Person.akiva f) ↔ g = tenth := by
  have a := t.siegeFirst
  have b := t.followed
  have c := t.later
  cases f <;> cases g <;> simp [month,event] at * <;> omega

theorem shimon_preserves_order (t : Timeline) : increasing t «shimon-bar-yochai» := by
  have b := t.followed
  have c := t.later
  have d := t.last
  intro f g h
  cases f <;> cases g <;>
    simp [month,event,show «shimon-bar-yochai» ≠ Person.akiva by decide] at * <;> omega

theorem identify_reading (t : Timeline) (p : Person) (hp : supports p) :
    increasing t p ↔ p = «shimon-bar-yochai» := by
  rcases hp with rfl | rfl
  · have q := akiva_inversions t fourth tenth (by decide)
    constructor
    · intro h
      exact False.elim (Nat.lt_asymm (h fourth tenth (by decide)) (q.mpr rfl))
    · intro e
      exact False.elim ((by decide : Person.akiva ≠ «shimon-bar-yochai») e)
  · exact ⟨fun _ => rfl, fun _ => shimon_preserves_order t⟩

def exampleTimeline : Timeline where
  atEvent e := match e with
    | .siege => 0 | .breach => 1 | .temple => 2 | .loss _ => 3 | .report _ => 4
  siegeFirst := by decide
  followed := by decide
  later := by decide
  last := by decide
end Talmud.FastOrder
