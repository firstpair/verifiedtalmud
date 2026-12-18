import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 8b:9–12, 9a:1–8,11–14.
MODEL: Half-open intervals of whole days. Separate the peak day of a wedding
from the rest of its celebration, then compare two full seven-day observances.
The calendar consequences are conditional on continuity as argued in 9a:11–14.
-/

namespace Talmud.DedicationWeek
open Catalog

def during (start days day : Nat) : Prop := start ≤ day ∧ day < start + days

/-- Only the primary day matters in these replies to the eve objection.
    The joy and exertion dates are independent inputs until specialized. -/
def conflict (sage : Person) (start days joy effort : Nat) : Prop :=
  ((sage = «shmuel-(amora)» ∨ sage = «rabbah-b-rav-huna» ∨
    sage = «rebbi-daniel-b-rav-qatina») ∧ during start days joy) ∨
  (sage = «ulla» ∧ during start days effort)

def attribution10 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "הא", "דרבה", "בר", "[רב]", "הונא", "דרב", "הוא", "דאמר", "רב", "דניאל", "בר", "קטינא", "אמר", "רב", "מנין", "שאין", "נושאין", "נשים", "במועד", "שנאמר", "(דברים", "טז,", "יד)", "ושמחת", "בחגך", "בחגך", "ולא", "באשתך"]
def attribution11 : List String := ["עולא", "אמר", "מפני", "הטורח", "רבי", "יצחק", "נפחא", "אמר", "מפני", "ביטול", "פריה", "ורביה"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution10.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution10.drop 3).take 2 = ["לרב", "יוסף"]) else
  if p = «rav» then decide ((attribution10.drop 17).take 3 = ["אמר", "רב", "מנין"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((attribution11.drop 4).take 3 = ["רבי", "יצחק", "נפחא"]) else
  false

theorem sharedDate (s n d : Nat) :
    (participant «abaye» = true ∧
     participant «rav-yosef-b-chiyya» = true ∧
     participant «rav» = true) ∧
    ((conflict «shmuel-(amora)» s n d d ∧ conflict «rabbah-b-rav-huna» s n d d ∧
     conflict «rebbi-daniel-b-rav-qatina» s n d d ∧ conflict «ulla» s n d d) ↔
    during s n d) := by
  refine ⟨by decide, ?_⟩
  simp [conflict, «rabbah-b-rav-huna», «ulla», «shmuel-(amora)»,
    «rebbi-daniel-b-rav-qatina»]

theorem separateDates (s n j e : Nat) :
    (participant «rabbi-yitzhak-nappaha» = true) ∧
    ((conflict «rabbah-b-rav-huna» s n j e ∧ ¬ conflict «ulla» s n j e) ↔
    during s n j ∧ ¬ during s n e) := by
  refine ⟨by decide, ?_⟩
  simp [conflict, «rabbah-b-rav-huna», «ulla», «shmuel-(amora)»,
    «rebbi-daniel-b-rav-qatina»]

theorem eve (d : Nat) :
    (∀ day, during d 7 day ∧ during (d+1) 7 day ↔ during (d+1) 6 day) ∧
    ¬ conflict «shmuel-(amora)» (d+1) 7 d d ∧
    ¬ conflict «rebbi-daniel-b-rav-qatina» (d+1) 7 d d ∧
    ¬ conflict «ulla» (d+1) 7 d d := by
  constructor
  · intro day
    unfold during
    omega
  · unfold conflict during
    omega

/-- Two seven-day events with the stated number of shared days.
    The total counts distinct days, so each shared day is counted once. -/
def feasts (king : Person) (shared total : Nat) : Prop :=
  king = «king-solomon» ∧ shared ≤ 7 ∧ total + shared = 7 + 7

theorem overlap (shared total : Nat) (h : feasts «king-solomon» shared total) :
    7 ≤ total ∧ total ≤ 14 ∧ (total = 7 ↔ shared = 7) ∧
    (total = 14 ↔ shared = 0) := by
  unfold feasts at h
  omega

theorem insufficientPrecedent (permits : Nat → Prop) :
    (∃ k, permits k ∧ feasts «king-solomon» k 14) ↔ permits 0 := by
  constructor
  · rintro ⟨k, hk, h⟩
    have noShared := (overlap _ _ h).2.2.2.mp rfl
    exact noShared ▸ hk
  · intro h
    exact ⟨0, h, rfl, by decide, rfl⟩

/-- Use 15 Tishrei as the first Sukkot date and count seven days back. -/
def consecutive (king : Person) (first : Nat) : Prop :=
  king = «king-solomon» ∧ first + 7 = 15

def reported (transmitter authority : Person) (first : Nat) : Prop :=
  transmitter = «rebbi-parnakh» ∧ authority = «rabbi-yochanan-b-napacha» ∧
  during first 7 10

theorem tenthDay (first : Nat) (h : consecutive «king-solomon» first) :
    first = 8 ∧ first + 2 = 10 ∧
      reported «rebbi-parnakh» «rabbi-yochanan-b-napacha» first := by
  simp only [reported, during, true_and]
  unfold consecutive at h
  omega

/-- An explicit alternative reading counts only suitable days. -/
def skipTenth (index : Nat) : Nat := if index < 3 then 7 + index else 8 + index

theorem skippedAlternative :
    (∀ i j, i < j → j < 14 → skipTenth i < skipTenth j) ∧
    (∀ i, i < 14 → skipTenth i ≠ 10) ∧
    (∀ i, i < 7 → skipTenth (7 + i) = 15 + i) := by
  unfold skipTenth
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    split <;> split <;> omega
  · intro i hi
    split <;> omega
  · intro i hi
    split <;> omega

/-- The consecutive eleven days inferred from Numbers 7:72. -/
def offeringDay (speaker : Person) (first day : Nat) : Prop :=
  speaker = «rav-nahman-b-yitzhak» ∧ during first 11 day

theorem everyWeekday (first weekday : Nat) (h : weekday < 7) :
    ∃ d, offeringDay «rav-nahman-b-yitzhak» first d ∧ d % 7 = weekday := by
  refine ⟨first + (weekday + 7 - first % 7) % 7, ⟨rfl, ?_⟩, ?_⟩
  · unfold during
    omega
  · omega

theorem ordinalInsufficient (first : Nat) :
    (first + 6) % 7 = 0 ↔ first % 7 = 1 := by
  omega

end Talmud.DedicationWeek
