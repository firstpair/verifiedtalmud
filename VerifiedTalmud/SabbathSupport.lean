import VerifiedTalmud.SabbathPortions
import VerifiedTalmud.WeeklyMeals

/-! Shabbat 118a:3–5. Separate the weekly charity threshold,
a traveler's supplies, and Ketubot 64b's household allowance.
MODEL: transfers reduce the number of meals assigned to weekdays,
without increasing inventory. The two positions are aligned only
as to the Sabbath count. -/
namespace Talmud.SabbathSupport
open Catalog SabbathPortions WeeklyMeals

theorem same_counts (v : Sabbath) (n : Nat) :
    (speaker .four = some «rabbi-hidqa») ∧
    (requiresMeals (speaker v) n ↔ n = required v) := by
  refine ⟨by rfl, ?_⟩
  rw [alternatives]; cases v <;> simp [speaker,required]

def week (p : Option Person) (stock friday after : Nat) :=
  friday ≤ 1 ∧ after ≤ 1 ∧ ∃ n, requiresMeals p n ∧ 12+n ≤ stock+friday+after

theorem ledger (v : Sabbath) (stock f a : Nat) :
    (speaker .four = some «rabbi-hidqa») ∧
    (week (speaker v) stock f a ↔ f ≤ 1 ∧ a ≤ 1 ∧ 12+required v ≤ stock+f+a) := by
  refine ⟨by rfl, ?_⟩
  simp [week,(same_counts v _).2]

theorem both_transfers (f a : Nat) :
    week (some «rabbi-hidqa») 14 f a ↔ f = 1 ∧ a = 1 := by
  rw [show some «rabbi-hidqa» = speaker .four from rfl,(ledger .four _ _ _).2]
  simp [required]; omega

theorem preserve_friday (v : Sabbath) (a : Nat) :
    (speaker .four = some «rabbi-hidqa») ∧
    (week (speaker v) 14 0 a ↔ v = .three ∧ a = 1) := by
  refine ⟨by rfl, ?_⟩
  rw [(ledger v _ _ _).2]; cases v <;> simp [required] <;> omega

theorem extra (n : Nat) :
    (∃ a, week (some «rabbi-hidqa») n 0 a) ↔ 15 ≤ n := by
  rw [show some «rabbi-hidqa» = speaker .four from rfl]
  simp only [(ledger .four _ _ _).2,required]
  constructor
  · rintro ⟨a,h⟩; omega
  · intro h; exact ⟨1,by omega⟩

def simple (p : Person) (stock : Nat) := p = «rabbi-akiva» ∧ 12+2 ≤ stock

theorem fallback (n : Nat) :
    (simple «rabbi-akiva» n ∧ ¬ ∃ a, week (some «rabbi-hidqa») n 0 a) ↔ n = 14 := by
  rw [extra]; simp [simple]; omega

theorem home_guest (s : Scale) (v : Sabbath) :
    week (speaker v) (meals s) 0 0 ↔ s = .half ∨ s = .small := by
  rw [(ledger v _ _ _).2,← (viable s v).2]
  simp [WeeklyMeals.fits]
  constructor
  · intro h; exact ⟨meals s - (12 + required v),by omega⟩
  · rintro ⟨g,e⟩; omega

-- The meal supplied for departure is not available during the stay.
def visit (p : Option Person) (carried sent : Nat) :=
  ∃ n, requiresMeals p n ∧ n ≤ carried+3 ∧ n+1 ≤ carried+3+sent

theorem visitor (c s : Nat) :
    visit (some «rabbi-hidqa») c s ↔ 1 ≤ c ∧ 2 ≤ c+s := by
  simp [visit,alternatives]; omega

theorem travel_grant (c : Nat) :
    (visit (some «rabbi-hidqa») c 1 ∧ ¬ visit (some «rabbi-hidqa») c 0) ↔ c = 1 := by
  rw [visitor,visitor]; omega

theorem difference (c s : Nat) :
    visit (some «rabbi-hidqa») (c+1) s ↔ visit none c s := by
  rw [visitor]; simp [visit,alternatives]; omega
end Talmud.SabbathSupport
