import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Rosh Hashanah 4:6–7 and 4:10

MODELING: distinguish local practice from fulfillment, and a verse
count from the other rules of selection. Positions are one-based.
-/

namespace Talmud.NewYearLiturgy
open Catalog
set_option autoImplicit false

inductive Region where
  | judea | galilee

/-- SOURCE: 4:6:1–3 and 4:7:1. Track the placement of Malkhuyot.
Either of the two regional orders fulfills this aspect of the service. -/
def custom : Region → Person
  | .judea => «rabbi-akiva»
  | .galilee => «rabbi-yohanan-b-nuri»

def accepted (r : Region) (order : Person) : Prop :=
  order = custom r ∨ order = custom (match r with
    | .judea => .galilee
    | .galilee => .judea)

def usha (leader order : Person) : Prop :=
  (leader = «rabbi-yishmael-b-yohanan-b-berokah» ∧ order = «rabbi-yohanan-b-nuri») ∨
  (leader = «rabbi-hananya-b-rabbi-yosei-hagelili» ∧ order = «rabbi-akiva»)

def yavneh (witness order : Person) : Prop :=
  witness = «rabban-shimon-b-gamliel-(ii)» ∧ order = «rabbi-akiva»

theorem both_regions (r : Region) (p : Person) :
    accepted r p ↔ p = «rabbi-yohanan-b-nuri» ∨ p = «rabbi-akiva» := by
  cases r <;> simp [accepted,custom,or_comm]

theorem usha_and_yavneh (r : Region) (a b : Person)
    (first : usha «rabbi-yishmael-b-yohanan-b-berokah» a)
    (second : usha «rabbi-hananya-b-rabbi-yosei-hagelili» b) :
    accepted r a ∧ accepted r b ∧ ¬ yavneh «rabban-shimon-b-gamliel-(ii)» a ∧
      yavneh «rabban-shimon-b-gamliel-(ii)» b := by
  simp [usha, «rabbi-yishmael-b-yohanan-b-berokah», «rabbi-hananya-b-rabbi-yosei-hagelili»]
    at first second
  subst a
  subst b
  simp [both_regions,yavneh,«rabbi-yohanan-b-nuri»,«rabbi-akiva»]

/-- DISPUTE: 4:6:4. Two extrapolations for Sanctification of the
Day. Generalize to an odd number of blessings solely for comparison. -/
def dayPosition (p : Person) (side slot : Nat) : Prop :=
  (p = «rabban-shimon-b-gamliel-(ii)» ∧ slot = side+1) ∨
  (p = «rabi» ∧ slot = 4)

theorem middle_and_fourth (side : Nat) :
    (∃ slot, dayPosition «rabban-shimon-b-gamliel-(ii)» side slot ∧
      dayPosition «rabi» side slot) ↔ 2*side + 1 = 7 := by
  simp [dayPosition, «rabban-shimon-b-gamliel-(ii)», «rabi»]
  omega

/-- SOURCE: 4:7:1,4. Compare the initial interpretation of three
for each theme with the later teaching of three in all. Restrict the
comparison to recitations already containing all three themes. -/
structure Verses where
  kingship : Nat
  memory : Nat
  shofar : Nat
  represented : 0 < kingship ∧ 0 < memory ∧ 0 < shofar

def total (v : Verses) := v.kingship + v.memory + v.shofar

def each (minimum : Nat) (v : Verses) : Prop :=
  minimum ≤ v.kingship ∧ minimum ≤ v.memory ∧ minimum ≤ v.shofar

def fulfills (p : Person) (pooled : Bool) (v : Verses) : Prop :=
  p = «rabbi-yohanan-b-nuri» ∧ (if pooled then 3 ≤ total v else each 3 v)

theorem redistribution (n : Nat) :
    (∃ v, total v = n ∧ fulfills «rabbi-yohanan-b-nuri» false v) ↔ 9 ≤ n := by
  constructor
  · rintro ⟨v,h,hv⟩
    simp [fulfills,each] at hv
    unfold total at h
    omega
  · intro h
    refine ⟨⟨3,3,n-6,by omega⟩, ?_⟩
    simp [fulfills,each,total]
    omega

theorem no_total_guarantees_each (n : Nat) (h : 9 ≤ n) :
    ∃ v, total v = n ∧ fulfills «rabbi-yohanan-b-nuri» true v ∧
      ¬ fulfills «rabbi-yohanan-b-nuri» false v := by
  refine ⟨⟨1,1,n-2,by omega⟩, ?_⟩
  simp [fulfills,each,total]
  omega

/-- DISPUTE: 4:10:2. One entry per straight-to-modulated transition,
true for a continuous transition. Assume all sound counts are met. -/
def transitions (p : Person) (joins : List Bool) : Prop :=
  (p = «rav» ∧ ∀ j ∈ joins, j = true) ∨ p = «abba-b-rab-huna»

theorem broken_transition (joins : List Bool) :
    (transitions «abba-b-rab-huna» joins ∧ ¬ transitions «rav» joins) ↔
      false ∈ joins := by
  simp [transitions,«rav»,«abba-b-rab-huna»]

/-- SOURCE: 4:10:3. A double-length uninterrupted straight blast
has actual endpoints only at 0 and finish. Rabbi Abba bar Zamina
reports Rabbi Zeira's reason for rejecting the intended halves. -/
def bounded (via source : Person) (finish start stop : Nat) : Prop :=
  via = «rebbi-abba-b-zamina» ∧ source = «rav-zera» ∧
  start = 0 ∧ stop = finish ∧ start < stop

theorem no_internal_cut (finish cut : Nat) (a : 0 < cut) (b : cut < finish) :
    bounded «rebbi-abba-b-zamina» «rav-zera» finish 0 finish ∧
    ¬ bounded «rebbi-abba-b-zamina» «rav-zera» finish 0 cut ∧
    ¬ bounded «rebbi-abba-b-zamina» «rav-zera» finish cut finish := by
  simp [bounded]
  omega

/-- SOURCE: 4:10:5. Combine two stated conditions only in the
service accompanying the shofar. No sufficiency claim for other
requirements of prayer. -/
def concentration (p : Person) (attentive : Bool) : Prop :=
  p = «rav-chisda» ∧ attentive = true

def fromStart (via source : Person) (arrival opening : Nat) : Prop :=
  via = «rebbi-ada-from-caesarea» ∧ source = «rabbi-yochanan-b-napacha» ∧ arrival ≤ opening

theorem independent_conditions (opening : Nat) :
    (∃ arrival, fromStart «rebbi-ada-from-caesarea» «rabbi-yochanan-b-napacha» arrival opening ∧
       ¬ concentration «rav-chisda» false) ∧
    (∃ arrival, concentration «rav-chisda» true ∧
       ¬ fromStart «rebbi-ada-from-caesarea» «rabbi-yochanan-b-napacha» arrival opening) := by
  exact ⟨⟨opening, ⟨rfl,rfl,Nat.le_refl _⟩, fun h => by cases h.2⟩,
    ⟨opening+1, ⟨rfl,rfl⟩, fun h => Nat.not_succ_le_self _ h.2.2⟩⟩

end Talmud.NewYearLiturgy
