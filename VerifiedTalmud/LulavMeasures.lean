import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 32b:3–12,18–22 and 33a:1–2.
MODEL: A handbreadth is thirty ticks, divisible by five and six. Compare
the two readings of the myrtle unit separately from which part of a lulav
to measure. Leaf counts use one representative base. No assumption about converting its extra handbreadth is needed.
-/

namespace Talmud.LulavMeasures
open Catalog

def edition (reporter sage : Person) (unit : Nat) : Prop :=
  sage = «rabbi-tarfon» ∧ ((reporter = «rav-dimi» ∧ 5*unit = 6*30) ∨
    (reporter = «ravin» ∧ 6*unit = 5*30))

def minimum (reporter : Person) (threshold : Nat) : Prop :=
  ∃ unit, edition reporter «rabbi-tarfon» unit ∧ threshold = 3*unit

theorem dimiMeasure (unit : Nat) (h : edition «rav-dimi» «rabbi-tarfon» unit) :
    unit = 36 ∧ 3*unit = 3*30 + 18 := by
  simp [edition, «rav-dimi», «ravin»] at h
  omega

theorem ravinMeasure (unit : Nat) (h : edition «ravin» «rabbi-tarfon» unit) :
    unit = 25 ∧ 3*unit = 2*30 + 15 := by
  simp [edition, «rav-dimi», «ravin»] at h
  omega

theorem discrepancy (d r : Nat) (hd : minimum «rav-dimi» d) (hr : minimum «ravin» r) :
    d = r + 33 ∧ r < 90 ∧ 90 < d := by
  obtain ⟨x,hx,rfl⟩ := hd
  obtain ⟨y,hy,rfl⟩ := hr
  have := dimiMeasure _ hx
  have := ravinMeasure _ hy
  omega

/-- Shmuel's stated three handbreadths in ordinary units. -/
def standard (authority : Person) (length : Nat) : Prop :=
  authority = «shmuel-(amora)» ∧ 90 ≤ length

theorem dimiGap (d x : Nat) (hd : minimum «rav-dimi» d) :
    (standard «shmuel-(amora)» x ∧ x < d) ↔ 90 ≤ x ∧ x < 108 := by
  obtain ⟨u,h,rfl⟩ := hd
  have := dimiMeasure _ h
  simp only [standard, true_and]
  omega

theorem ravinGap (r x : Nat) (hr : minimum «ravin» r) :
    (r ≤ x ∧ ¬ standard «shmuel-(amora)» x) ↔ 75 ≤ x ∧ x < 90 := by
  obtain ⟨u,h,rfl⟩ := hr
  have := ravinMeasure _ h
  simp only [standard, true_and]
  omega

theorem conservative (reader : Person) (n : Nat) (h : minimum reader n) :
    (∀ x, standard «shmuel-(amora)» x → n ≤ x) ↔ reader = «ravin» := by
  obtain ⟨u,⟨_,h⟩,rfl⟩ := h
  rcases h with ⟨rfl,hu⟩ | ⟨rfl,hu⟩
  · have hne : «rav-dimi» ≠ «ravin» := by decide
    constructor
    · intro k
      have := k 90 ⟨rfl, by decide⟩
      omega
    · exact fun e => (hne e).elim
  · exact ⟨fun _ => rfl, fun _ _ hx => by unfold standard at hx; omega⟩

/-- Ordinary four-handbreadth test with a three-handbreadth myrtle. -/
def tall (authority : Person) (spine tips : Nat) : Prop :=
  (authority = «shmuel-(amora)» ∧ spine + tips ≥ 120) ∨
  (authority = «rabbi-yochanan-b-napacha» ∧ spine ≥ 120)

theorem leavesMatter (s t : Nat) :
    (tall «shmuel-(amora)» s t ∧ ¬ tall «rabbi-yochanan-b-napacha» s t) ↔
    0 < 120 - s ∧ 120 - s ≤ t := by
  simp [tall, «shmuel-(amora)», «rabbi-yochanan-b-napacha»]
  omega

theorem sameOverall (x : Nat) (hx : 120 ≤ x) :
    tall «shmuel-(amora)» x 0 ∧ tall «shmuel-(amora)» 119 (x-119) ∧
    tall «rabbi-yochanan-b-napacha» x 0 ∧
    ¬ tall «rabbi-yochanan-b-napacha» 119 (x-119) := by
  simp [tall, «shmuel-(amora)», «rabbi-yochanan-b-napacha»]
  omega

/-- The second measurement concerns density. Count leaves at this base
    separately from a leaf covering the pair from a lower base. -/
def sameBase (sage : Person) (here : Nat) : Prop :=
  sage = «rav-yehudah-b-yechezkel» ∧ 3 ≤ here

def preferred (seeker : Person) (here lower : Nat) : Prop :=
  seeker = «rav-aha-b-rava» ∧ here = 2 ∧ lower = 1

theorem countInsufficient (here lower : Nat)
    (h : preferred «rav-aha-b-rava» here lower) :
    here + lower = 3 ∧ ¬ sameBase «rav-yehudah-b-yechezkel» here ∧
    sameBase «rav-yehudah-b-yechezkel» (here + lower) := by
  unfold preferred at h
  simp [sameBase]
  omega

/-- Whole leaves, with a strict majority lost at this base. -/
def majorityLoss (sage : Person) (original lost : Nat) : Prop :=
  lost ≤ original ∧ original < 2*lost ∧ sameBase sage (original-lost)

theorem minimumFoliage (n : Nat) :
    (∃ lost, majorityLoss «rav-yehudah-b-yechezkel» n lost) ↔ n ≥ 7 := by
  constructor
  · rintro ⟨k,_,_,_,_⟩
    omega
  · intro h
    exact ⟨n-3, by omega, by omega, rfl, by omega⟩

def egyptian (teacher : Person) (n : Nat) : Prop :=
  teacher = «abaye» ∧ n = 7

theorem exactLoss (n k : Nat) (h : egyptian «abaye» n) :
    majorityLoss «rav-yehudah-b-yechezkel» n k ↔ k = 4 := by
  unfold egyptian at h
  simp only [majorityLoss, sameBase, true_and]
  omega

theorem locationMatters (n a b : Nat) (h : egyptian «abaye» n)
    (loss : 2*(a+b) < 2*n) :
    (sameBase «rav-yehudah-b-yechezkel» a ∧
     sameBase «rav-yehudah-b-yechezkel» b) ↔ a = 3 ∧ b = 3 := by
  unfold egyptian at h
  simp only [sameBase, true_and]
  omega

end Talmud.LulavMeasures
