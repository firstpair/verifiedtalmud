import VerifiedTalmud.Catalog

/-! Rosh Hashanah 18a:7–9 and Yevamot 105a:13–15.
SOURCE: רבא / רבה are distinct speakers in these witnesses. Both
narratives name רבה and אביי as descendants. MODELING: a positive
route is what the speaker explicitly offers. Absence of such a route
does not imply denial of atonement. No causal claim about longevity. -/
namespace Talmud.HouseEli
open Catalog

inductive Account where | roshHashanah | yevamot
  deriving DecidableEq
open Account

def first : Account → Person
  | roshHashanah => «rava»
  | yevamot => «rabbah-b-nachmani»

def offers (w : Account) (house teacher : Person) (study kindness : Prop) :=
  house = «eli» ∧ ((teacher = first w ∧ study) ∨
    (teacher = «abaye» ∧ kindness ∧ (w = roshHashanah → study)))

theorem first_route (w : Account) (p : Person) :
    offers w «eli» p True False ↔
      (w = roshHashanah ∧ p = «rava») ∨ (w = yevamot ∧ p = «rabbah-b-nachmani») := by
  cases w <;> simp [offers,first]

theorem distinct_speakers :
    ¬ ∃ p, ∀ w, offers w «eli» p True False := by
  rintro ⟨p,h⟩
  have a := (first_route roshHashanah p).mp (h roshHashanah)
  have b := (first_route yevamot p).mp (h yevamot)
  simp at a b
  exact (by decide : «rava» ≠ «rabbah-b-nachmani») (a.symm.trans b)

theorem abaye_route (w : Account) (t k : Prop) :
    offers w «eli» «abaye» t k ↔ k ∧ (w = roshHashanah → t) := by
  cases w <;> simp [offers, first, show «abaye» ≠ «rava» by decide,
    show «abaye» ≠ «rabbah-b-nachmani» by decide]

theorem different_conditions (t k : Prop) :
    (offers yevamot «eli» «abaye» t k ∧ ¬ offers roshHashanah «eli» «abaye» t k) ↔ k ∧ ¬ t := by
  simp only [abaye_route]
  grind

theorem common (p : Person) (t k : Prop) :
    (∀ w, offers w «eli» p t k) ↔ p = «abaye» ∧ t ∧ k := by
  constructor
  · intro h
    have a := (h roshHashanah).2
    have b := (h yevamot).2
    have x : «rava» ≠ «rabbah-b-nachmani» := by decide
    have y : «abaye» ≠ «rava» := by decide
    simp only [first] at a b
    grind
  · rintro ⟨rfl,ht,hk⟩ w
    exact (abaye_route w t k).mpr ⟨hk,fun _ => ht⟩

theorem no_offering_alone (w : Account) (p : Person) :
    ¬ offers w «eli» p False False := by simp [offers]

-- Record study for both. Silence about Rabba's other activity is not a denial.
def years (p : Person) (n : Nat) :=
  (p = «rabbah-b-nachmani» ∧ n = 40) ∨ (p = «abaye» ∧ n = 60)

theorem illustration (w : Account) :
    (∃ n, years (first w) n) ↔ w = yevamot := by
  cases w <;> simp [years,first, show «rava» ≠ «rabbah-b-nachmani» by decide,
    show «rava» ≠ «abaye» by decide]

theorem comparison (p q : Person) (m n : Nat) (a : years p m) (b : years q n) :
    m < n ↔ p = «rabbah-b-nachmani» ∧ q = «abaye» ∧ n = m + 20 := by
  unfold years at *
  grind

theorem narrated_pair (w : Account) :
    offers w «eli» «abaye» True True ∧ (∃ n, years «abaye» n ∧
    ∃ m, years «rabbah-b-nachmani» m ∧ 2*n = 3*m) := by
  exact ⟨(abaye_route w _ _).mpr ⟨trivial,fun _ => trivial⟩,60,.inr ⟨rfl,rfl⟩,
    40,.inl ⟨rfl,rfl⟩,rfl⟩

-- "Perhaps you are of Eli's family" is a hypothesis, not a converse.
def family (adviser ancestor : Person) (related studied lived : Prop) :=
  adviser = «rabban-yochanan-b-zakkai» ∧ ancestor = «eli» ∧
  (related → studied → lived) ∧ studied ∧ lived

theorem ancestry_open (p : Prop) :
    family «rabban-yochanan-b-zakkai» «eli» p True True ∧
    family «rabban-yochanan-b-zakkai» «eli» (¬ p) True True := by
  simp [family]

end Talmud.HouseEli
