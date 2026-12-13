import VerifiedTalmud.Catalog

/-!
# Counting Hebrew letters, Sotah 36a:12–13 and 36b:8–9

SOURCE: Six names on each stone, twenty-five letters on each. We use
the first baraita's arrangement as expanded by the Davidson translation.
The following alternative in 36a:14–36b:3 is a different arrangement.
MODELING: Unpointed consonantal strings, without spaces. Use the five
letters זבולן instead of the modern index label זבולון. The spelling
choices for Joseph and Benjamin are the only two switches. A Person
key identifies the tribe through its eponym. It is independent of
the spelling written on a stone. We reconstruct the stated arithmetic,
without identifying an extant inscription or deciding a historical text.
-/

namespace Talmud.Ephod
open Catalog

abbrev Stone := List (Person × String)

def first : Stone :=
  [(judah,"יהודה"), (reuben,"ראובן"), (simeon,"שמעון"),
   (levi,"לוי"), (dan,"דן"), (naftali,"נפתלי")]

def second (heh yod : Bool) : Stone :=
  [(gad,"גד"), (asher,"אשר"), (issachar,"יששכר"), (zevulun,"זבולן"),
   (joseph, if heh then "יהוסף" else "יוסף"),
   (benjamin, if yod then "בנימין" else "בנימן")]

def keys (s : Stone) := s.map Prod.fst
def letters (s : Stone) := (s.map (fun entry => entry.2.length)).sum

theorem first_stone :
    keys first = [judah,reuben,simeon,levi,dan,naftali] ∧
    first.length = 6 ∧ letters first = 25 := by decide

theorem stable_names (h y : Bool) :
    keys (second h y) = [gad,asher,issachar,zevulun,joseph,benjamin] ∧
    (keys (first ++ second h y)).Nodup ∧ (second h y).length = 6 := by
  cases h <;> cases y <;> decide

theorem spelling_count (h y : Bool) :
    letters (second h y) = 24 + h.toNat + y.toNat ∧
    letters (first ++ second h y) = 49 + h.toNat + y.toNat := by
  cases h <;> cases y <;> decide

theorem invariant_order (a b : Stone) (p : a.Perm b) : letters a = letters b := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [letters] at ih ⊢; exact ih
  | swap x y xs => simp [letters]; omega
  | trans _ _ hab hbc => exact hab.trans hbc

theorem valid_permutation (h y : Bool) (a b : Stone)
    (p : a.Perm first) (q : b.Perm (second h y)) :
    (letters a = 25 ∧ letters b = 25) ↔ h ≠ y := by
  rw [invariant_order _ _ p, invariant_order _ _ q]
  cases h <;> cases y <;> decide

/-- Two accounts of the extra letter. A separate condition formalizes
the reading of כתולדותם in the objection at 36b:9. -/
def proposal (teacher subject : Person) (h y : Bool) : Prop :=
  (teacher = «rabbi-yitzhak» ∧ subject = joseph ∧ h = true ∧ y = false) ∨
  (teacher = «rav-nahman-b-yitzhak» ∧ subject = benjamin ∧ h = false ∧ y = true)

def birthNames (s : Stone) : Prop :=
  (joseph,"יוסף") ∈ s ∧ (benjamin,"בנימין") ∈ s

theorem proposals_exhaust (h y : Bool) :
    letters (first ++ second h y) = 50 ↔
      proposal «rabbi-yitzhak» joseph h y ∨ proposal «rav-nahman-b-yitzhak» benjamin h y := by
  unfold proposal
  cases h <;> cases y <;> decide

theorem yitzhak_objection (h y : Bool) (p : proposal «rabbi-yitzhak» joseph h y) :
    letters (second h y) = 25 ∧ (joseph,"יהוסף") ∈ second h y ∧
    (joseph,"יוסף") ∉ second h y := by
  rcases p with ⟨_,_,rfl,rfl⟩ | ⟨bad,_⟩
  · decide
  · contradiction

theorem birth_filter (teacher subject : Person) (h y : Bool)
    (p : proposal teacher subject h y) :
    birthNames (second h y) ↔ teacher = «rav-nahman-b-yitzhak» ∧ subject = benjamin := by
  rcases p with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> unfold birthNames <;> decide

theorem unique_birth_reading (h y : Bool) :
    (letters (second h y) = 25 ∧ (joseph,"יוסף") ∈ second h y) ↔
    proposal «rav-nahman-b-yitzhak» benjamin h y := by
  unfold proposal
  cases h <;> cases y <;> decide

/-- Countercheck using the index spelling in place of the model spelling.
This does not propose a third historical solution. -/
def relabel (who : Person) (label : String) (s : Stone) : Stone :=
  s.map fun entry => if entry.1 = who then (who,label) else entry

theorem modern_label (h y : Bool) :
    letters (relabel zevulun "זבולון" (second h y)) = letters (second h y) + 1 ∧
    (letters (relabel zevulun "זבולון" (second h y)) = 25 ↔ h = false ∧ y = false) := by
  cases h <;> cases y <;> decide

end Talmud.Ephod

/-!
# Counting covenants, Sotah 37b:1–7 and Jerusalem Sotah 7:4:4

Count the paired mountains as one occasion. The anonymous list and
Rabbi Shimon's replacement have the same length. The Jerusalem count
with twelve instances is not the same as the population calculation.
-/

namespace Talmud.Covenants
open Catalog

inductive Occasion
  | sinai | tent | mountains | moab
  deriving DecidableEq

open Occasion

def occasions (teacher : Option Person) : List Occasion :=
  if teacher = some «shimon-bar-yochai» then [sinai,tent,moab] else [sinai,mountains,moab]

/-- Blessing or curse, general or particular, four obligations. -/
def units (sites : List Occasion) (instances : Nat) := sites.length * (2*2*4) * instances

theorem changed_site (s : Occasion) :
    (s ∈ occasions (some «shimon-bar-yochai») ∧ s ∉ occasions none ↔ s = tent) ∧
    (s ∈ occasions none ∧ s ∉ occasions (some «shimon-bar-yochai») ↔ s = mountains) := by
  cases s <;> simp [occasions]

theorem site_invariance (k : Nat) :
    units (occasions (some «shimon-bar-yochai»)) k = units (occasions none) k ∧
    units (occasions none) k = 48*k := by
  simp [units, occasions]

theorem jerusalem_scale (k : Nat) :
    units (occasions (some «shimon-bar-yochai»)) k = 576 ↔ k = 12 := by
  rw [(site_invariance k).1,(site_invariance k).2]
  omega

/-- MODELING: the second order of responsibility in the Davidson
reading of Rav Mesharshiya's distinction adds a population factor.
Counts include oneself as in 37b:5. We do not assume that the two
localities attached to Shimon ben Yehuda in the witnesses coincide. -/
def reckoning (interpreter : Person) (secondOrder : Bool) (population : Nat) (n : Nat) : Prop :=
  interpreter = «rav-mesharshiya» ∧
    n = units (occasions (some «shimon-bar-yochai»)) population *
      (if secondOrder then population else 1)

theorem second_factor (p a b : Nat)
    (ha : reckoning «rav-mesharshiya» false p a) (hb : reckoning «rav-mesharshiya» true p b) :
    a = 48*p ∧ b = a*p := by
  simp [reckoning, units, occasions] at ha hb
  rw [ha]
  exact ⟨rfl, hb⟩

theorem additional_responsibility (p a b : Nat) (hp : 0 < p)
    (ha : reckoning «rav-mesharshiya» false p a) (hb : reckoning «rav-mesharshiya» true p b) :
    a < b ↔ 1 < p := by
  obtain ⟨h,e⟩ := second_factor p a b ha hb
  rw [e]
  constructor
  · intro lt
    by_cases one : p = 1
    · simp [one] at lt
    · omega
  · intro hgt
    have step := Nat.mul_lt_mul_of_pos_left hgt (show 0 < a by omega)
    simpa using step

theorem desert_population :
    reckoning «rav-mesharshiya» false 603550 28970400 ∧
    reckoning «rav-mesharshiya» true 603550 (28970400*603550) := by
  simp [reckoning, units, occasions]

end Talmud.Covenants
