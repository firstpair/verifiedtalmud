import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 14a:19,23–14b:9. Compare Rabbi Hiyya's capacity for
Solomon's Sea with Rami bar Yehezkel's shape and the two biblical
measures, then test Abaye's account of the heap.
MODELING: Five units of height, width ten, square area 100, round area
75 per the passage's approximation. A ritual bath takes three cubic
cubits or forty se'a. A bat takes three se'a. Counts of square and
round layers alone do not encode order. To infer their disposition one
needs a round rim and the additional assumption of one transition.
Use linear equalities throughout to avoid rounding partial baths.
-/

namespace Talmud.EruvinMeasures
open Catalog

def volume (square round : Nat) := 100*square + 75*round

def capacity (reporter maker : Person) (square round : Nat) :=
  reporter = «rabbi-chiyya» ∧ maker = «king-solomon» ∧
  square + round = 5 ∧ volume square round = 3*150

def layers (reporter maker : Person) (square round : Nat) :=
  reporter = «rami-b-yechezkel» ∧ maker = «king-solomon» ∧
  square = 3 ∧ round = 2

def attribution7 : List String := ["לא", "סלקא", "דעתך", "דכתיב", "(מלכים", "א", "ז,", "כו)", "אלפים", "בת", "יכיל", "בת", "כמה", "הויא", "שלש", "סאין", "דכתיב", "(יחזקאל", "מה,", "יד)", "מעשר", "הבת", "מן", "הכור", "דהוה", "להו", "שיתא", "אלפי", "גריוי"]

def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((attribution7.drop 17).take 1 = ["(יחזקאל"]) else
  false

theorem inverse (s r : Nat) :
    capacity «rabbi-chiyya» «king-solomon» s r ↔
      layers «rami-b-yechezkel» «king-solomon» s r := by
  simp [capacity, layers, volume]
  omega

theorem square_and_round_bounds (s r : Nat) (h : capacity «rabbi-chiyya» «king-solomon» s r) :
    volume 5 0 = volume s r + 50 ∧ volume s r = volume 0 5 + 75 := by
  simp [capacity, volume] at h ⊢
  omega

theorem component_split (s r : Nat) (h : layers «rami-b-yechezkel» «king-solomon» s r) :
    volume s 0 = 3*100 ∧ volume 0 r = 3*50 ∧ volume s 0 = 2 * volume 0 r := by
  simp [layers, volume] at h ⊢
  omega

theorem sensitivity (s r : Nat) (h : s + r = 5) :
    (volume s r > 3*150 ↔ r < 2) ∧ (volume s r < 3*150 ↔ r > 2) := by
  unfold volume
  omega

/-- A concrete obstruction to deriving the order solely from the count.
Read lists from bottom to top. True means round. -/
def fits (reporter maker : Person) (xs : List Bool) :=
  capacity reporter maker (xs.count false) (xs.count true) ∧ xs.getLast? = some true

theorem rim_does_not_fix_order :
    ∃ xs ys, fits «rabbi-chiyya» «king-solomon» xs ∧
      fits «rabbi-chiyya» «king-solomon» ys ∧ xs ≠ ys := by
  refine ⟨[false,false,false,true,true], [false,true,false,false,true], ?_⟩
  simp [fits, capacity, volume]

def liquid (s r bat : Nat) :=
  s+r = 5 ∧ volume s r * 40 = 3 * (bat * 3)

theorem kings_agrees (s r : Nat) :
    (participant «ezekiel» = true) ∧
    (liquid s r 2000 ↔ capacity «rabbi-chiyya» «king-solomon» s r) := by
  refine ⟨by decide, ?_⟩
  simp [liquid, capacity]
  omega

theorem one_round_excess (s : Nat) (h : s+1=5) :
    volume s 1 = 3*150 + 25 ∧ ¬ liquid s 1 2000 := by
  simp [liquid, volume]
  omega

theorem chronicles_cannot_be_liquid (s r : Nat) : ¬ liquid s r 3000 := by
  unfold liquid volume
  omega

/-- The excess is one third of the heaped total, in a common unit. -/
def heap (sage : Person) (wet dry : Nat) :=
  sage = «abaye» ∧ wet ≤ dry ∧ 3*(dry-wet) = dry

theorem heap_denominator (w d : Nat) :
    heap «abaye» w d ↔ 2*(d-w) = w ∧ w ≤ d := by
  unfold heap
  simp
  omega

theorem two_measures (s r d : Nat) (h : layers «rami-b-yechezkel» «king-solomon» s r) :
    (∃ w, liquid s r w ∧ heap «abaye» w d) ↔ d = 3000 := by
  simp [layers] at h
  unfold liquid volume heap
  constructor
  · rintro ⟨w, h₁, h₂⟩
    omega
  · intro hd
    exact ⟨2000, ⟨by omega, by omega⟩, rfl, by omega, by omega⟩

theorem calibration (d : Nat) :
    (heap «abaye» 40 d ↔ d = 2*30) ∧
    (heap «abaye» 40 d ↔ heap «abaye» 2000 (50*d)) := by
  simp [heap]
  omega

end Talmud.EruvinMeasures
