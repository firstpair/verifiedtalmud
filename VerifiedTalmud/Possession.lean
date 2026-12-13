import VerifiedTalmud.Catalog

namespace Talmud.Possession
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Bava Batra 3:2–5.
Separate the duration of occupation, possible objections, and
the conditions on a protest. No test alone establishes ownership. -/

def grain (p : Person) (first last : Nat) : Prop :=
  (p = «rabbi-yishmael-b-elisha» ∧ 3 ≤ first ∧ 3 ≤ last) ∨
  (p = «rabbi-akiva» ∧ 1 ≤ first ∧ 1 ≤ last)

theorem month_gap (a b : Nat) :
    (grain «rabbi-akiva» a b ∧ ¬ grain «rabbi-yishmael-b-elisha» a b) ↔
    min a b = 1 ∨ min a b = 2 := by
  simp [grain, «rabbi-yishmael-b-elisha», «rabbi-akiva»]
  omega

theorem eighteen_insufficient :
    ¬ ∃ rule : Nat → Prop, ∀ a b, 1 ≤ a → a ≤ 12 → 1 ≤ b → b ≤ 12 →
      (grain «rabbi-yishmael-b-elisha» a b ↔ rule (a+12+b)) := by
  rintro ⟨f,h⟩
  have a := h 3 3 (by decide) (by decide) (by decide) (by decide)
  have b := h 1 5 (by decide) (by decide) (by decide) (by decide)
  simp [grain,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at a b
  exact b a

theorem robust_total (n : Nat) (range : 14 ≤ n ∧ n ≤ 36) :
    (∀ a b, 1 ≤ a → a ≤ 12 → 1 ≤ b → b ≤ 12 → a+12+b = n →
       grain «rabbi-yishmael-b-elisha» a b) ↔ 26 < n := by
  simp [grain,«rabbi-yishmael-b-elisha»,«rabbi-akiva»]
  constructor
  · intro h
    have a := h 1 (n-13)
    have b := h 2 (n-14)
    omega
  · intro a b c
    omega

/-! SOURCE: 3:3:1. Fix a first year of possession, then compare
notification and return times in whole months in a 36-month model. -/
def returns (speaker : Person) (notify travel : Nat) : Prop :=
  speaker = «rabbi-yehudah-b-ilai» ∧ 12 + notify + travel ≤ 36

theorem symmetric_budget (n : Nat) :
    returns «rabbi-yehudah-b-ilai» n n ↔ n ≤ 12 := by
  simp [returns]
  omega

theorem return_needs_slack (a b extra : Nat) :
    returns «rabbi-yehudah-b-ilai» (a+extra) b ↔
      returns «rabbi-yehudah-b-ilai» a b ∧ extra ≤ 24 - (a+b) := by
  simp [returns]
  omega

/-! SOURCE: 3:3:4–5. The two grounds for objection are distinct.
Passage through this screen supplies no other element of a claim. -/
def clears (speaker : Person) (flight crossRegion : Prop) : Prop :=
  speaker = «shmuel-(amora)» ∨ (speaker = «rav» ∧ ¬ flight ∧ ¬ crossRegion)

theorem regional_gap (f c : Prop) :
    (clears «shmuel-(amora)» f c ∧ ¬ clears «rav» f c) ↔ f ∨ c := by
  simp [clears,«shmuel-(amora)»,«rav»]
  grind

def locality (speaker : Person) (sameTown sameProvince : Prop) : Prop :=
  speaker = «rabbi-elazar-b-pedat» ∧ sameTown ∧ sameProvince

theorem sight_not_enough :
    ¬ (∀ visible town province : Prop, visible →
      locality «rabbi-elazar-b-pedat» town province) := by
  intro h
  exact (h True False False trivial).2.1

/-! 3:3:8. Two reports about Rabbi Yohanan disagree over whether a
court is necessary. Limit the comparison to court and workers. -/
inductive Venue where
  | court | workers
  deriving DecidableEq

def venue (authority : Person) (strict : Bool) (v : Venue) : Prop :=
  authority = «shmuel-(amora)» ∨
  (authority = «rabbi-yochanan-b-napacha» ∧ (strict = false ∨ v = .court))

theorem venue_distinguishes (v : Venue) :
    (venue «shmuel-(amora)» false v ∧
      venue «rabbi-yochanan-b-napacha» false v ∧
      ¬ venue «rabbi-yochanan-b-napacha» true v) ↔ v = .workers := by
  cases v <;> simp [venue,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»]

/-- 'Every three years' and 'in each of the three years' give two
readings. Compare a single three-year period before extrapolating. -/
def inPeriod (authority : Person) (annual : Bool) (protest : Nat → Prop) : Prop :=
  authority = «shmuel-(amora)» ∧
    if annual then ∀ i, i < 3 → protest i else ∃ i, i < 3 ∧ protest i

theorem annual_stronger :
    (∀ p, inPeriod «shmuel-(amora)» true p → inPeriod «shmuel-(amora)» false p) ∧
    ¬ (∀ p, inPeriod «shmuel-(amora)» false p → inPeriod «shmuel-(amora)» true p) := by
  constructor
  · intro p h
    have every : ∀ i, i < 3 → p i := h.2
    exact ⟨rfl,0,by decide,every 0 (by decide)⟩
  · intro h
    have every : ∀ i, i < 3 → i = 0 :=
      (h (fun i => i = 0) ⟨rfl,0,by decide,rfl⟩).2
    exact absurd (every 1 (by decide)) (by decide)

def hearing (a b c : Person) : Prop :=
  a = «hilqiah-b-tobi» ∧ b = «rav-huna» ∧ c = «rav-hiyya-b-rav»

def reported (speaker source : Person) (period : Nat → Prop) : Prop :=
  speaker = «rav-hiyya-b-rav» ∧ source = «rav» ∧ period 0

def repeatTest (speaker : Person) (period : Nat → Prop) (n : Nat) : Prop :=
  speaker = «shmuel-(amora)» ∧ ∀ i, i < n → period i

theorem six_year_case (p : Nat → Prop) (judge : Person)
    (h : hearing «hilqiah-b-tobi» «rav-huna» judge) :
    (reported judge «rav» p ∧ ¬ repeatTest «shmuel-(amora)» p 2) ↔
    judge = «rav-hiyya-b-rav» ∧ p 0 ∧ ¬ p 1 := by
  have e := h.2.2
  simp [reported,repeatTest,e]
  grind

theorem renewal_gap (n : Nat) (pos : 0 < n) :
    (∃ p, reported «rav-hiyya-b-rav» «rav» p ∧ ¬ repeatTest «shmuel-(amora)» p n) ↔
    2 ≤ n := by
  constructor
  · rintro ⟨p,h,bad⟩
    by_cases hn : 2 ≤ n
    · exact hn
    · apply False.elim
      apply bad
      refine ⟨rfl,?_⟩
      intro i hi
      have e : i = 0 := by omega
      exact e.symm ▸ h.2.2
  · intro hn
    refine ⟨fun i => i = 0, ⟨rfl,rfl,rfl⟩,?_⟩
    intro h
    exact absurd (h.2 1 hn) (by decide)

/-- 3:5:3. Compare only the objection due to sharecropping. -/
def sharecropper (speaker : Person) (temporary : Prop) : Prop :=
  speaker = «rav-huna» ∧ temporary

theorem temporary_only (temp : Prop) :
    (sharecropper «rav-huna» temp ∧
     ¬ sharecropper «rabbi-yochanan-b-napacha» temp ∧
     ¬ sharecropper «rabbi-shimon-b-lakish» temp) ↔ temp := by
  simp [sharecropper,«rav-huna»,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

end Talmud.Possession
