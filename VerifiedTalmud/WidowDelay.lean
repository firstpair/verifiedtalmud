import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 104a:9–17, 104b:2–5,8–17.
DISPUTE: Opposite residential presumptions and the effect of producing
the contract. The question of proportional forfeiture at 104a:14
is expressly unresolved. Separate the principal claim from the
additional sum and from later rights in the produce.
MODELING: Years are completed, so 25 marks the passed deadline.
Assume no prior claim, fixed residence and no other obstacle. Fixed
annual spending is only a test of the answer to Abaye, never an
assertion about the actual spending or contract of Marta bat Baitos.
-/

namespace Talmud.WidowDelay
open Catalog

def reported (reporter authority : Person) (husbandHome : Prop) (years : Nat) :=
  reporter = «rabbi-meir» ∧ authority = «rabban-shimon-b-gamliel-(ii)» ∧
    (¬ husbandHome ∨ years < 25)

def sages (husbandHome : Prop) (years : Nat) := husbandHome ∨ years < 25

theorem opposite_presumptions (home : Prop) (y : Nat) :
    (reported «rabbi-meir» «rabban-shimon-b-gamliel-(ii)» home y ↔ sages home y) ↔
    y < 25 := by
  simp [reported,sages]
  grind

def answer (respondent questioner : Person) (document home : Prop) (y : Nat) :=
  respondent = «rav-nachman-b-yaakov» ∧ questioner = «rav-nahman-b-hisda» ∧
    (document ∨ sages home y)

theorem document_effect (h : Prop) (y : Nat) :
    (answer «rav-nachman-b-yaakov» «rav-nahman-b-hisda» True h y ∧
     ¬ answer «rav-nachman-b-yaakov» «rav-nahman-b-hisda» False h y) ↔
    ¬ h ∧ y ≥ 25 := by
  simp [answer,sages]

theorem one_year_change (doc h : Prop) (y : Nat) :
    (answer «rav-nachman-b-yaakov» «rav-nahman-b-hisda» doc h y ∧
     ¬ answer «rav-nachman-b-yaakov» «rav-nahman-b-hisda» doc h (y+1)) ↔
    ¬ doc ∧ ¬ h ∧ y = 24 := by
  simp [answer,sages]
  grind

def wealthComparison (respondent wealthySubject : Person) (small large low high : Nat) :=
  respondent = «rav-yosef-b-chiyya» ∧ wealthySubject = «marta-the-daughter-of-boethus» ∧
    small < large ∧ small = 25*low ∧ large = 25*high

theorem spending_scale (small large low high : Nat)
    (h : wealthComparison «rav-yosef-b-chiyya» «marta-the-daughter-of-boethus»
       small large low high) :
    low < high ∧ large-small = 25*(high-low) := by
  unfold wealthComparison at h
  omega

/-- For a nominal amount 25·u compare two possible paths to zero. -/
def endpoint (teacher : Person) (value : Nat → Nat) (u : Nat) :=
  teacher = «rabbi-meir» ∧ value 0 = 25*u ∧ value 25 = 0

theorem prorating_undecided (u y : Nat) (hu : 0 < u) (early : 0 < y) (late : y < 25) :
    ∃ a b, endpoint «rabbi-meir» a u ∧ endpoint «rabbi-meir» b u ∧
      a y = 25*u ∧ b y = (25-y)*u ∧ b y < a y := by
  refine ⟨fun t => if t < 25 then 25*u else 0, fun t => (25-t)*u, ?_⟩
  simp [endpoint,late]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hu

def additional (teacher : Person) (extra recover : Nat) :=
  (teacher = «bar-kappara» ∧ recover = extra) ∨
  (teacher = «rabbi-yochanan-b-napacha» ∧ recover = 0)

theorem addition_gap (extra x y : Nat)
    (b : additional «bar-kappara» extra x)
    (a : additional «rabbi-yochanan-b-napacha» extra y) :
    (x = y ↔ extra = 0) ∧ x-y = extra := by
  simp [additional, «bar-kappara», «rabbi-yochanan-b-napacha»] at a b
  omega

/-- Extend the rationale only as a test of the reported embarrassment. -/
def exceptional (judge provider : Person) (home embarrassed : Prop) (years : Nat) :=
  judge = «rabba-bar-sheila» ∧ provider = «rav-chiya-arikha» ∧
  (sages home years ∨ embarrassed)

theorem personal_support (h e : Prop) (y : Nat) :
    (exceptional «rabba-bar-sheila» «rav-chiya-arikha» h e y ∧ ¬ sages h y) ↔
    ¬ h ∧ 25 ≤ y ∧ e := by
  simp [exceptional,sages]
  grind

def produceTest (reviewer : Person) (claim identifiesEstate : Prop) :=
  reviewer = «rava» ∧ claim ∧ identifiesEstate

theorem valid_claim_defective_instrument :
    let claim := exceptional «rabba-bar-sheila» «rav-chiya-arikha» False True 25
    claim ∧ ¬ produceTest «rava» claim False := by
  simp [exceptional,produceTest]

/-- Values initially equal, before improvement of the wrong parcel
and depreciation of the estate parcel. This models the risk only. -/
def mistakenSwap (reviewer : Person) (initial gain loss kept returned : Nat) :=
  reviewer = «rava» ∧ loss ≤ initial ∧ kept = initial - loss ∧ returned = initial+gain

theorem misidentification_cost (v g l k r : Nat) (h : mistakenSwap «rava» v g l k r) :
    r-k = g+l ∧ (r = k ↔ g = 0 ∧ l = 0) := by
  unfold mistakenSwap at h
  omega

end Talmud.WidowDelay
