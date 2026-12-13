import VerifiedTalmud.Catalog

namespace Talmud.Journey
open Catalog

/- SOURCE: Jerusalem Pesachim 9:2:1. Index successive positions
on an outward path by natural numbers. The first outside position
is the courtyard boundary. Modi'in determines the more distant mark.
This is a distance test only, independent of the traveller's ability. -/
def far (speaker : Person) (gate modiin position : Nat) :=
  (speaker = Person.akiva ∧ modiin ≤ position) ∨
  (speaker = Person.eliezer ∧ gate ≤ position)

def dottedHe (speaker : Person) (gate position : Nat) :=
  speaker = «rabbi-yose-b-chalafta» ∧ gate ≤ position

theorem difference (gate modiin position : Nat) :
    (far Person.eliezer gate modiin position ∧ ¬ far Person.akiva gate modiin position) ↔
      gate ≤ position ∧ position < modiin := by
  simp [far,show Person.akiva ≠ Person.eliezer by decide,
    show Person.eliezer ≠ Person.akiva by decide]

theorem yose_support (gate modiin position : Nat) (h : gate ≤ modiin) :
    (dottedHe «rabbi-yose-b-chalafta» gate position ↔
      far Person.eliezer gate modiin position) ∧
    (far Person.akiva gate modiin position →
      dottedHe «rabbi-yose-b-chalafta» gate position) := by
  simp [far,dottedHe,show Person.akiva ≠ Person.eliezer by decide,
    show Person.eliezer ≠ Person.akiva by decide]
  omega

theorem edge (gate modiin : Nat) (h : gate < modiin) :
    (far Person.eliezer gate modiin (modiin - 1) ∧
     ¬ far Person.akiva gate modiin (modiin - 1)) ∧
    far Person.eliezer gate modiin modiin ∧ far Person.akiva gate modiin modiin := by
  rw [difference]
  exact ⟨by omega,Or.inr ⟨rfl,by omega⟩,Or.inl ⟨rfl,Nat.le_refl _⟩⟩

/- 9:2:2. Simon reports a dispute between Hiyya the Great and
Bar Kappara. He gives no assignment. Keep both bijections.
"distance" means distance from the relevant boundary at a point
before nightfall. The 2,000-cubit condition applies to the meal
test even if arrival for the meal itself is feasible. -/
structure Access where
  meal : Bool
  pouring : Bool
  distance : Nat

def qualifies (mealTest : Bool) (a : Access) :=
  if mealTest then a.meal = true ∧ a.distance ≤ 2000 else a.pouring = true

def report (reporter left right : Person) (swap : Bool) (a : Access) (x y : Prop) :=
  reporter = «rabbi-simon» ∧ left = «rabbi-chiyya» ∧ right = «bar-kappara» ∧
  (x ↔ qualifies swap a) ∧ (y ↔ qualifies (!swap) a)

theorem shared_answer {a : Access} {swap : Bool} {x y : Prop}
    (h : report «rabbi-simon» «rabbi-chiyya» «bar-kappara» swap a x y) :
    (x ∧ y ↔ a.meal = true ∧ a.distance ≤ 2000 ∧ a.pouring = true) ∧
    (x ∨ y ↔ (a.meal = true ∧ a.distance ≤ 2000) ∨ a.pouring = true) := by
  rw [h.2.2.2.1,h.2.2.2.2]
  cases swap <;> simp [qualifies] <;> grind

theorem cannot_assign {a : Access} {x y : Prop}
    (h : report «rabbi-simon» «rabbi-chiyya» «bar-kappara» true a x y) :
    report «rabbi-simon» «rabbi-chiyya» «bar-kappara» false a y x ∧
      (¬ (x ↔ y) → ¬ report «rabbi-simon» «rabbi-chiyya» «bar-kappara» false a x y) := by
  refine ⟨⟨rfl,rfl,rfl,h.2.2.2.2,h.2.2.2.1⟩,?_⟩
  intro diff k
  exact diff (k.2.2.2.1.trans h.2.2.2.2.symm)

theorem disagreement {a : Access} {swap : Bool} {x y : Prop}
    (h : report «rabbi-simon» «rabbi-chiyya» «bar-kappara» swap a x y)
    (earlier : a.pouring = true → a.meal = true ∧ a.distance ≤ 2000) :
    (¬ (x ↔ y)) ↔ a.meal = true ∧ a.distance ≤ 2000 ∧ a.pouring = false := by
  rw [h.2.2.2.1,h.2.2.2.2]
  cases swap <;> simp [qualifies] <;> grind

theorem approach_limit (d : Nat) {swap : Bool} {x y : Prop}
    (h : report «rabbi-simon» «rabbi-chiyya» «bar-kappara» swap ⟨true,false,d⟩ x y) :
    (x ∨ y ↔ d ≤ 2000) ∧ ¬ (x ∧ y) := by
  simpa using And.intro (shared_answer h).2 (shared_answer h).1

/- 9:2:2. Zeira cites exclusions from liability. Model only
the force of those exclusions. A case left open by the baraita
need not entail liability. -/
structure Traveller where
  near : Bool
  impaired : Bool
  horse : Bool
  leftEarly : Bool

def excluded (reporter : Person) (t : Traveller) :=
  reporter = «rav-zera» ∧
  ((t.near = true ∧ t.impaired = true) ∨
   (t.near = false ∧ t.horse = true) ∨
   (t.near = true ∧ t.leftEarly = true))

theorem location_insufficient :
    ∃ t u, t.near = u.near ∧ t.horse = u.horse ∧ t.leftEarly = u.leftEarly ∧
      excluded «rav-zera» t ∧ ¬ excluded «rav-zera» u := by
  refine ⟨⟨true,true,false,false⟩,⟨true,false,false,false⟩,?_⟩
  unfold excluded
  decide

theorem three_exclusions (liable : Traveller → Prop)
    (h : ∀ t, excluded «rav-zera» t → ¬ liable t) (t : Traveller) (k : liable t) :
    (t.near = true → t.impaired = false ∧ t.leftEarly = false) ∧
    (t.near = false → t.horse = false) := by
  have g : ¬ excluded «rav-zera» t := fun e => h _ e k
  simp [excluded] at g
  grind

/- 9:2:4. Compare marked and unmarked letter counts. The Rabbis
give a strict majority rule in either direction. Their tie verdict
is unstated. Rabbi's one-dot reading is tested on רחוקה only. -/
def prefersDot (speaker : Option Person) (tie : Bool) (marked plain : Nat) :=
  (speaker = none ∧ (plain < marked ∨ (plain = marked ∧ tie = true))) ∨
  (speaker = some rabi ∧ marked = 1 ∧ plain = 4)

theorem tie_scope (marked plain : Nat) :
    (prefersDot none true marked plain ∧ ¬ prefersDot none false marked plain) ↔
      marked = plain := by
  simp [prefersDot]
  omega

theorem one_dot (tie : Bool) :
    prefersDot (some rabi) tie 1 4 ∧ ¬ prefersDot none tie 1 4 := by
  simp [prefersDot]

end Talmud.Journey
