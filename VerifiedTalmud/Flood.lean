import VerifiedTalmud.Catalog

/-!
# Noah's Flood. Rosh Hashanah 11b–12a and Sanhedrin 69b

MODELING: Month labels 1 through 12 in the ordinary Nisan sequence.
The half-cycle comparison is between labels only. We do not calculate
an elapsed day count, an absolute date or any astronomical phenomenon.
The age argument below follows the passage's whole-year arithmetic.
-/

namespace Talmud.Flood
open Catalog

/-- With Nisan numbered one, Tishrei is seven. A month is second
relative to an origin when its offset is one modulo twelve. -/
def second (origin month : Nat) : Prop :=
  1 ≤ origin ∧ origin ≤ 12 ∧ 1 ≤ month ∧ month ≤ 12 ∧ month % 12 = (origin + 1) % 12

theorem unique_origin (a b m : Nat) (ha : second a m) (hb : second b m) :
    a = b := by
  unfold second at *
  omega

theorem opposite_origins (a x y : Nat) (ha : second a x) (hb : second (a+6) y) :
    y = x + 6 ∨ x = y + 6 := by
  unfold second at *
  omega

def dated (speaker subject : Person) (origin month day : Nat) : Prop :=
  subject = noah ∧ day = 17 ∧ second origin month ∧
    ((speaker = «rabbi-yehoshua-b-hananyah» ∧ origin = 1) ∨
     (speaker = Person.eliezer ∧ origin = 7))

private theorem distinct : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide

theorem spring_reading (origin month day : Nat) :
    dated «rabbi-yehoshua-b-hananyah» noah origin month day ↔
    origin = 1 ∧ month = 2 ∧ day = 17 := by
  simp [dated, distinct, second]
  omega

theorem autumn_reading (origin month day : Nat) :
    dated Person.eliezer noah origin month day ↔ origin = 7 ∧ month = 8 ∧ day = 17 := by
  simp [dated, Ne.symm distinct, second]
  omega

theorem both_dates (a b m n d e : Nat)
    (h : dated «rabbi-yehoshua-b-hananyah» noah a m d)
    (k : dated Person.eliezer noah b n e) :
    d = e ∧ m + 6 = n ∧ ¬ second 1 n ∧ ¬ second 7 m := by
  rw [spring_reading] at h
  rw [autumn_reading] at k
  unfold second
  omega

/-- RH 12a:5. In this report the calendar used for the seasons can
be fixed while the one used in dating the Flood varies. -/
inductive School where
  | israel | nations

inductive Purpose where
  | flood | seasons
  deriving DecidableEq

def follows : School → Purpose → Person
  | .israel, .flood => Person.eliezer
  | _, _ => «rabbi-yehoshua-b-hananyah»

theorem different_purposes (p : Purpose) :
    (follows .israel p = Person.eliezer ∧
      follows .nations p = «rabbi-yehoshua-b-hananyah») ↔ p = .flood := by
  cases p <;> decide

theorem same_seasons :
    follows .israel .seasons = «rabbi-yehoshua-b-hananyah» ∧
    follows .nations .seasons = «rabbi-yehoshua-b-hananyah» ∧
    follows .israel .flood ≠ follows .nations .flood := by decide

/-! ## Sanhedrin 69b:15–17

Birth positions below are Noah's numbered years. A smaller position
means an earlier birth. We separate the age equation from the extra
premise that the three sons occupy distinct years 500, 501 and 502.
We do not infer a ranking of wisdom from the arithmetic.
-/

def ages (father son grandson : Person) (start elapsed age : Nat) : Prop :=
  father = noah ∧ son = shem ∧ grandson = arpachshad ∧
  elapsed = 2 ∧ age = 100 ∧ start + age = 600 + elapsed

theorem birth_position (start elapsed age : Nat)
    (h : ages noah shem arpachshad start elapsed age) :
    start = 502 ∧ 600 - start = 98 := by
  unfold ages at h
  omega

theorem listed_first (elapsed age : Nat) (he : elapsed = 2)
    (h : 500 + age = 600 + elapsed) :
    age = 102 ∧ ¬ ages noah shem arpachshad 500 elapsed age := by
  unfold ages
  omega

/-- Test the three sons as distinct occupants of a three-year span.
No premise about which of Ham and Japheth comes first. -/
def spanOf (a b c : Person) (s h j : Nat) : Prop :=
  a = shem ∧ b = ham ∧ c = yefet ∧
  500 ≤ s ∧ s ≤ 502 ∧ 500 ≤ h ∧ h ≤ 502 ∧ 500 ≤ j ∧ j ≤ 502 ∧
  s ≠ h ∧ h ≠ j ∧ s ≠ j

theorem remaining_orders (s h j : Nat) (f : ages noah shem arpachshad s 2 100) :
    spanOf shem ham yefet s h j ↔ (h = 500 ∧ j = 501) ∨ (h = 501 ∧ j = 500) := by
  have := (birth_position _ _ _ f).1
  simp [spanOf]
  omega

theorem oldest_open :
    ∃ s, ages noah shem arpachshad s 2 100 ∧
    spanOf shem ham yefet s 500 501 ∧ spanOf shem ham yefet s 501 500 := by
  refine ⟨502, ?_⟩
  unfold ages spanOf
  decide

def elder (speaker brother : Person) (s h j : Nat) : Prop :=
  speaker = «rav-zevid» ∧ brother = yefet ∧ j < s ∧ j < h

theorem zevid_order (s h j : Nat) (f : ages noah shem arpachshad s 2 100)
    (b : spanOf shem ham yefet s h j) :
    elder «rav-zevid» yefet s h j ↔ j = 500 ∧ h = 501 ∧ s = 502 := by
  have := (birth_position _ _ _ f).1
  rw [remaining_orders s h j f] at b
  simp [elder]
  omega

end Talmud.Flood
