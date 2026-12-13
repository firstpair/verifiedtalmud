import VerifiedTalmud.Catalog

namespace Talmud.JerusalemNazir
open Catalog

/- SOURCE: Jerusalem Nazir 3:6:1–2. Rabbi Yehuda gives fourteen
years. Yose ben Abun reports two explanations, without specifying
which is Hiyya bar Yosef's and which is Yohanan's. The reply to
the extra thirty days permits omitting months in a report of years.

MODELING: Use complete years and a remainder in days. Test only
a remainder shorter than the next year. There is no assumption
that the successive years have the same length. -/
inductive Explanation where | noImpurity | shortReturn | fullReturn
  deriving DecidableEq
open Explanation

def span (term : Nat) : Explanation → Nat × Nat
  | noImpurity => (term + term, 0)
  | shortReturn => (term + term, 30)
  | fullReturn => (term + term + term, 0)

def records (reporter subject : Person) (yearsOnly : Bool) (term next : Nat) (e : Explanation) :=
  reporter = «rabbi-yehudah-b-ilai» ∧ subject = «queen-helena» ∧
  (span term e).2 < next ∧ (span term e).1 = 2 * term ∧
  (yearsOnly = true ∨ (span term e).2 = 0)

theorem readings (yearsOnly : Bool) (term next : Nat) (positive : 0 < term) (long : 30 < next)
    (e : Explanation) :
    records «rabbi-yehudah-b-ilai» «queen-helena» yearsOnly term next e ↔
    e = noImpurity ∨ (yearsOnly = true ∧ e = shortReturn) := by
  cases e <;> simp [records,span,long] <;> omega

theorem change_of_precision (term next : Nat) (positive : 0 < term) (long : 30 < next)
    (e : Explanation) :
    (records «rabbi-yehudah-b-ilai» «queen-helena» true term next e ∧
      ¬ records «rabbi-yehudah-b-ilai» «queen-helena» false term next e) ↔
    e = shortReturn := by
  rw [readings _ _ _ positive long,readings _ _ _ positive long]
  cases e <;> simp

theorem three_accounts (next : Nat) (h : 30 < next) :
    span 7 fullReturn = (21,0) ∧ span 7 shortReturn = (14,30) ∧
    span 7 noImpurity = (14,0) ∧
    (∀ e, records «rabbi-yehudah-b-ilai» «queen-helena» true 7 next e ↔
      e ≠ fullReturn) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro e
  rw [readings _ _ _ (by decide) h]
  cases e <;> simp

def dispute (reporter first second : Person) (x y : Explanation) :=
  reporter = «rebbi-yose-b-rebbu-abun» ∧ first = «rav-hiyya-b-yosef» ∧
  second = «rabbi-yochanan-b-napacha» ∧
  ((x = shortReturn ∧ y = noImpurity) ∨ (x = noImpurity ∧ y = shortReturn))

theorem unassigned (x y : Explanation)
    (h : dispute «rebbi-yose-b-rebbu-abun» «rav-hiyya-b-yosef» «rabbi-yochanan-b-napacha» x y) :
    dispute «rebbi-yose-b-rebbu-abun» «rav-hiyya-b-yosef» «rabbi-yochanan-b-napacha» y x ∧
    (span 7 x).1 = (span 7 y).1 ∧ (span 7 x).2 ≠ (span 7 y).2 := by
  rcases h.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [dispute,span]

theorem both_fit (x y : Explanation) (yearsOnly : Bool) (next : Nat) (long : 30 < next)
    (h : dispute «rebbi-yose-b-rebbu-abun» «rav-hiyya-b-yosef» «rabbi-yochanan-b-napacha» x y) :
    (records «rabbi-yehudah-b-ilai» «queen-helena» yearsOnly 7 next x ∧
     records «rabbi-yehudah-b-ilai» «queen-helena» yearsOnly 7 next y) ↔ yearsOnly = true := by
  rw [readings _ _ _ (by decide) long,readings _ _ _ (by decide) long]
  rcases h.2.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/- 3:7:1–2. Two groups give the counts two and five. Distinguish
the reports given as totals from counting aloud, taking Rav's
"detailing" as the second form. The positive outcome is two terms
and the negative outcome is zero. Do not identify the schools with
their founders or import the separate tradition at 3:7:3. -/
inductive School where | houseHillel | houseShammai
  deriving DecidableEq
open School

def twoTerms (reader : Person) (s : School) (counted : Bool) :=
  (reader = rav ∧ (counted = true ∨ s = houseHillel)) ∨
  (reader = «rabbi-yochanan-b-napacha» ∧ counted = true ∧ s = houseHillel)

theorem exact_dispute (s : School) (counted : Bool) :
    (twoTerms rav s counted ∧ ¬ twoTerms «rabbi-yochanan-b-napacha» s counted) ↔
    (counted = true ∧ s = houseShammai) ∨ (counted = false ∧ s = houseHillel) := by
  cases counted <;> cases s <;> unfold twoTerms <;> decide

theorem school_dispute (counted : Bool) :
    (¬ (twoTerms rav houseHillel counted ↔ twoTerms rav houseShammai counted) ↔
      counted = false) ∧
    (¬ (twoTerms «rabbi-yochanan-b-napacha» houseHillel counted ↔
      twoTerms «rabbi-yochanan-b-napacha» houseShammai counted) ↔ counted = true) := by
  cases counted <;> unfold twoTerms <;> decide

theorem unique_form (s : School) :
    (twoTerms rav s true ↔ twoTerms «rabbi-yochanan-b-napacha» s true) ↔
      ¬ (twoTerms rav s false ↔ twoTerms «rabbi-yochanan-b-napacha» s false) := by
  cases s <;> unfold twoTerms <;> decide

/- 3:7:2. Hold the act of counting money fixed. The wallet versus
bundle discrepancy is internal to the act. Distinguish an internal
conflict between individuals from one between two complete groups.
Use the explicit rule for a discrepancy subsequent to the event. -/
def stands (reader : Person) (groups internal : Bool) :=
  internal = false ∨ (reader = rav ∧ groups = true)

theorem wallet (groups internal : Bool) :
    (stands rav groups internal ∧ ¬ stands «rabbi-yochanan-b-napacha» groups internal)
    ↔ groups = true ∧ internal = true := by
  cases groups <;> cases internal <;> unfold stands <;> decide

theorem groups_alone :
    ¬ ∃ f : Bool → Prop, ∀ groups internal,
      (f groups ↔ stands «rabbi-yochanan-b-napacha» groups internal) := by
  rintro ⟨f,h⟩
  have k := (h true true).mp ((h true false).mpr (Or.inl rfl))
  exact (show ¬ stands «rabbi-yochanan-b-napacha» true true by unfold stands; decide) k

end Talmud.JerusalemNazir
