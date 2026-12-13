import VerifiedTalmud.Catalog

/-! Jerusalem Megillah 4:2:2–4:3:4 (numbering by halakhah).
Rav Huna's minimum for a reading by three people and its proposed
extension to each of two disjoint groups in a seven-reader service.
A minimum permits longer readings. Distinguish disagreement on the
minimum from an inability to meet both lower bounds at once. -/
namespace Talmud.VerseCounts
open Catalog

def enough (source : Person) (base repetitions splits : Nat) :=
  source = «rav-huna» ∧ 10 ≤ base + repetitions + splits

theorem eight (repeatCount splitCount : Nat) :
    enough «rav-huna» 8 repeatCount splitCount ↔ 2 ≤ repeatCount + splitCount := by
  simp [enough]
  omega

theorem two_methods (base n : Nat) :
    enough «rav-huna» base n 0 ↔ enough «rav-huna» base 0 n := by
  simp [enough]

theorem insufficient_splits (base available : Nat) :
    (∃ n, n ≤ available ∧ enough «rav-huna» base 0 n) ↔ 10 ≤ base + available := by
  simp [enough]
  exact ⟨fun ⟨_,h,k⟩ => by omega,fun h => ⟨_,Nat.le_refl _,h⟩⟩

theorem three_parts (a b c : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) :
    enough «rav-huna» (a+b+c) 0 0 ↔ 4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c := by
  simp [enough]
  omega

/-- Eleazar's test groups the first six as two triples. Each total
of at least ten admits three portions of at least three. -/
def grouping (questioner : Person) (n : Nat) :=
  questioner = «rebbi-eleazar-from-merom» ∧
  ∃ a b c, enough «rav-huna» a 0 0 ∧ enough «rav-huna» b 0 0 ∧
    3 ≤ c ∧ a + b + c = n

theorem sharp_bound (n : Nat) :
    grouping «rebbi-eleazar-from-merom» n ↔ 23 ≤ n := by
  simp only [grouping, enough, Nat.add_zero, true_and]
  constructor
  · rintro ⟨a,b,c,x,y,z,e⟩
    omega
  · intro h
    exact ⟨10,10,n-20,by omega⟩

theorem exact_minimum (a b c : Nat)
    (ha : enough «rav-huna» a 0 0) (hb : enough «rav-huna» b 0 0) (hc : 3 ≤ c) :
    a+b+c = 23 ↔ a = 10 ∧ b = 10 ∧ c = 3 := by
  unfold enough at *
  omega

theorem contested_lengths (n : Nat) :
    (21 ≤ n ∧ ¬grouping «rebbi-eleazar-from-merom» n) ↔ n = 21 ∨ n = 22 := by
  rw [sharp_bound]
  omega

/-- The weekday and Sabbath counts refer to reading slots, even
when a single qualified reader repeats. -/
def slots (festival atonement : Bool) (n : Nat) :=
  if atonement then 6 ≤ n else if festival then 5 ≤ n else 7 ≤ n

theorem sixth_slot (n : Nat) :
    (slots false true n ∧ ¬ slots false false n) ↔ n = 6 := by
  simp [slots]
  omega

def separate (teacher : Person) (total : Nat) :=
  teacher = rav ∧ ∃ readers, slots false false readers ∧ total = readers + 1

theorem with_closer (total : Nat) :
    separate rav total ↔ 8 ≤ total := by
  simp [separate,slots]
  constructor
  · rintro ⟨n,h,e⟩
    omega
  · intro h
    exact ⟨total-1,by omega⟩

def prophets (speaker : Person) (interpreter : Bool) (n : Nat) :=
  speaker = «rebbi-hananiah-b-pazi» ∧ (if interpreter then 3 else 21) ≤ n

theorem difference (n : Nat) :
    (prophets «rebbi-hananiah-b-pazi» true n ∧
      ¬prophets «rebbi-hananiah-b-pazi» false n) ↔ 3 ≤ n ∧ n < 21 := by
  simp [prophets]

theorem infer_interpreter (p : Person) (interprets : Person → Bool)
    (read : prophets «rebbi-hananiah-b-pazi» (interprets p) 3) :
    interprets p = true := by
  cases h : interprets p <;> simp [h,prophets] at *

theorem explanation (interprets : Person → Bool) (n : Nat) (upper : n < 21) :
    prophets «rebbi-hananiah-b-pazi» (interprets «rabbi-yochanan-b-napacha») n ↔
    3 ≤ n ∧ interprets «rabbi-yochanan-b-napacha» = true := by
  cases h : interprets «rabbi-yochanan-b-napacha» <;> simp [prophets] <;> omega

end Talmud.VerseCounts
