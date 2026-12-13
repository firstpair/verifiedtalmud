import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 16a:8,14–20, 16b:1–16 and 17a:1–11.
DISPUTE: Is the issue what intervening days establish, or whether
known Sabbaths are themselves distinct? These are competing accounts
of Rabbi Akiva's exchange with Rabbi Eliezer, not three rulings.
MODELING: One primary labor, one lapse. A pair of acts may be split
by date or by subcategory. Full acts are distinct from the two half
acts later discussed. We test selected arguments before subsequent
objections, without claiming to settle the sugya.
-/

namespace Talmud.SabbathQuestions
open Catalog

/-- dayQuestion means the case where the day was forgotten.
distinct means separate entities when the day was known. -/
def account (reader : Person) (dayQuestion distinct : Bool) :=
  (reader = «rabbah-b-nachmani» ∧ dayQuestion = false ∧ distinct = false) ∨
  (reader = «abaye» ∧ dayQuestion = true ∧ distinct = false) ∨
  (reader = «rav-chisda» ∧ dayQuestion = true ∧ distinct = true)

theorem result_does_not_fix_question (q : Bool) :
    account «rabbah-b-nachmani» q false ↔ account «abaye» (!q) false := by
  cases q <;> simp [account, «rabbah-b-nachmani», «abaye», «rav-chisda»]

theorem question_does_not_fix_result (d : Bool) :
    account «abaye» true d ↔ account «rav-chisda» true (!d) := by
  cases d <;> simp [account, «rabbah-b-nachmani», «abaye», «rav-chisda»]

theorem possible_profiles (q d : Bool) :
    (∃ p, account p q d) ↔ (d = true → q = true) := by
  constructor
  · rintro ⟨p,h⟩
    unfold account at h
    grind
  · intro h
    cases q <;> cases d
    · exact ⟨«rabbah-b-nachmani», Or.inl ⟨rfl,rfl,rfl⟩⟩
    · simp at h
    · exact ⟨«abaye», Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    · exact ⟨«rav-chisda», Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

/-- Test the independent axes in Rava's explanation at 16a:16. -/
def splitActs (divideDays divideKinds differentDays differentKinds : Prop) :=
  (divideDays ∧ differentDays) ∨ (divideKinds ∧ differentKinds)

theorem independent_tests (d k d' k' : Prop) :
    ((splitActs d k True False ↔ splitActs d' k' True False) ∧
     (splitActs d k False True ↔ splitActs d' k' False True)) ↔
    ∀ x y, splitActs d k x y ↔ splitActs d' k' x y := by
  simp only [splitActs]
  constructor
  · intro h x y
    grind
  · intro h
    exact ⟨h True False, h False True⟩

theorem joint_test_insufficient :
    (splitActs True False True True ↔ splitActs False True True True) ∧
    ¬ (∀ x y, splitActs True False x y ↔ splitActs False True x y) := by
  rw [← independent_tests]
  simp [splitActs]

/-- One letter on each of two Sabbaths. Rabban Gamliel discounts
intervening awareness of a half-measure. Distinct entities still split. -/
def letters (teacher : Person) (distinct dayForgotten : Bool) :=
  teacher = «rabban-gamliel» ∧ (dayForgotten = true ∨ distinct = false)

theorem reconciliation (d : Bool) :
    ((∃ x, letters «rabban-gamliel» d x) ∧
     (∃ y, ¬ letters «rabban-gamliel» d y)) ↔ d = true := by
  cases d <;> simp [letters]

theorem conditional_identification (reader : Person) (q d : Bool)
    (a : account reader q d)
    (h : ∃ y, ¬ letters «rabban-gamliel» d y) :
    reader = «rav-chisda» ∧ q = true := by
  have := (reconciliation d).mp ⟨⟨true,rfl,Or.inl rfl⟩,h⟩
  unfold account at a
  grind

/-- Rava's reply distinguishes a different issue: two half-fig
quantities within one lapse, delivered into distinct public domains. -/
def combines (reader teacher : Person) (sameDomain : Prop) :=
  reader = «rava» ∧ (teacher = «rabban-gamliel» ∨
    (teacher = «rabbi-eliezer-b-hyrcanus» ∧ sameDomain))

theorem reply (same : Prop) :
    (¬ letters «rabban-gamliel» true false ∧
     combines «rava» «rabban-gamliel» same ∧
     ¬ combines «rava» «rabbi-eliezer-b-hyrcanus» same) ↔ ¬ same := by
  simp [letters, combines, «rabban-gamliel», «rabbi-eliezer-b-hyrcanus»]

end Talmud.SabbathQuestions
