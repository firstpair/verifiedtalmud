import VerifiedTalmud.Catalog

/-!
SOURCE: Tamid 33b:11 identifies seven daily psalms. Rosh Hashanah 31a:2–7
explains them, and 31a:9–12 distinguishes two Sabbath rotations.
MODELING: Day zero is Sunday. For the Sabbath rotations, week zero is a
chosen common origin. Phase results depend on that choice, period lengths
do not. Attribution records the tradition being modeled.
-/
namespace Talmud.TempleSong
open Catalog

def song (i : Fin 7) : Nat :=
  match i.val with
  | 0 => 24
  | 1 => 48
  | 2 => 82
  | 3 => 94
  | 4 => 81
  | 5 => 93
  | _ => 92

def psalm (day : Nat) := song ⟨day % 7, by omega⟩

theorem psalm_recovers_weekday (a b : Nat) :
    psalm a = psalm b ↔ a % 7 = b % 7 := by
  have h : ∀ i j : Fin 7, song i = song j ↔ i.val = j.val := by decide
  exact h ⟨a % 7, by omega⟩ ⟨b % 7, by omega⟩

inductive Theme | creation | futureRest deriving DecidableEq
def reading (teacher : Person) (day : Nat) : Option (Nat × Theme) :=
  if teacher = Person.akiva then
    some (psalm day, if day % 7 = 6 then .futureRest else .creation)
  else if teacher = «rabbi-nehemiyah» then some (psalm day, .creation)
  else none

theorem same_text (d : Nat) :
    (reading Person.akiva d).map Prod.fst =
    (reading «rabbi-nehemiyah» d).map Prod.fst := by
  simp [reading, show «rabbi-nehemiyah» ≠ Person.akiva by decide]

theorem dispute_exactly_psalm_92 (d : Nat) :
    reading Person.akiva d ≠ reading «rabbi-nehemiyah» d ↔ psalm d = 92 := by
  rw [show psalm d = 92 ↔ d % 7 = 6 from psalm_recovers_weekday d 6]
  by_cases h : d % 7 = 6 <;>
    simp [reading, show «rabbi-nehemiyah» ≠ Person.akiva by decide, h]

def cycle (teacher : Person) : Nat :=
  if teacher = rav then 6 else if teacher = «rabbi-yochanan-b-napacha» then 3 else 0

def sectionAt (teacher : Person) (w : Nat) := w % cycle teacher
def rounds (teacher : Person) (w : Nat) := w / cycle teacher

theorem afternoon_determined (w : Nat) :
    sectionAt «rabbi-yochanan-b-napacha» w = sectionAt rav w % 3 := by
  change w % 3 = w % 6 % 3
  omega

theorem same_afternoon_different_musaf (w : Nat) :
    sectionAt «rabbi-yochanan-b-napacha» (w+3) = sectionAt «rabbi-yochanan-b-napacha» w ∧
    sectionAt rav (w+3) ≠ sectionAt rav w := by
  change (w+3) % 3 = w % 3 ∧ (w+3) % 6 ≠ w % 6
  omega

theorem joint_return (w step : Nat) :
    (sectionAt rav (w+step) = sectionAt rav w ∧
     sectionAt «rabbi-yochanan-b-napacha» (w+step) = sectionAt «rabbi-yochanan-b-napacha» w)
     ↔ 6 ∣ step := by
  change ((w+step) % 6 = w % 6 ∧ (w+step) % 3 = w % 3) ↔ 6 ∣ step
  omega

def testimony (witness : Person) (first second : Nat) : Prop :=
  witness = «rabbi-yose-b-chalafta» ∧ second = 2 * first

theorem yose_exact_windows (w : Nat) :
    testimony «rabbi-yose-b-chalafta» (rounds rav w) (rounds «rabbi-yochanan-b-napacha» w)
      ↔ sectionAt rav w < 3 := by
  change (_ = _ ∧ w / 3 = 2 * (w / 6)) ↔ w % 6 < 3
  simp
  omega

theorem yose_full_rounds (n : Nat) :
    testimony «rabbi-yose-b-chalafta» (rounds rav (6*n))
      (rounds «rabbi-yochanan-b-napacha» (6*n)) := by
  rw [yose_exact_windows]
  change 6*n % 6 < 3
  omega

/- Zevachim 89a:1–3. Compare the four services only by recurrence.
   The hypothesis supplies the strict frequencies, independent of year length. -/
structure Year where
  daily : Nat
  sabbath : Nat
  newMoon : Nat
  newYear : Nat
  ds : sabbath < daily
  sm : newMoon < sabbath
  my : newYear < newMoon

def Service (y : Year) (a : Nat) :=
  a = y.daily ∨ a = y.sabbath ∨ a = y.newMoon ∨ a = y.newYear

structure Schedule (y : Year) where
  slot : Nat → Nat
  priority : ∀ a b, Service y a → Service y b → b < a → slot a < slot b

def compact (y : Year) : Schedule y where
  slot a := if a = y.daily then 0 else if a = y.sabbath then 1 else if a = y.newMoon then 2 else 3
  priority := by
    have hd := y.ds
    have hs := y.sm
    have hm := y.my
    unfold Service
    intros
    grind

theorem four_slots (y : Year) (s : Schedule y) :
    s.slot y.daily + 3 ≤ s.slot y.newYear := by
  have hds := s.priority _ _ (by simp [Service]) (by simp [Service]) y.ds
  have hsm := s.priority _ _ (by simp [Service]) (by simp [Service]) y.sm
  have hmy := s.priority _ _ (by simp [Service]) (by simp [Service]) y.my
  omega

theorem unique_compact_order (y : Year) (s : Schedule y) (h : s.slot y.newYear ≤ 3) :
    s.slot y.daily = 0 ∧ s.slot y.sabbath = 1 ∧
    s.slot y.newMoon = 2 ∧ s.slot y.newYear = 3 := by
  have hds := s.priority _ _ (by simp [Service]) (by simp [Service]) y.ds
  have hsm := s.priority _ _ (by simp [Service]) (by simp [Service]) y.sm
  have hmy := s.priority _ _ (by simp [Service]) (by simp [Service]) y.my
  omega
end Talmud.TempleSong
