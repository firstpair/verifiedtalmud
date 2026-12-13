import VerifiedTalmud.SabbathQuestions
import VerifiedTalmud.Catalog

namespace Talmud.PairedQuestions
open Catalog
set_option autoImplicit false

open SabbathQuestions

/- Fix the two affirmative possibilities separately. A pair of observations
   is diagnostic if agreement on them forces the whole two-factor rule. -/
def diagnostic (reporter questioner : Person) (a b c d : Prop) :=
  reporter = «rava» ∧ questioner = «rabbi-akiva» ∧
  ∀ x y z w, (splitActs x y a b ↔ splitActs z w a b) →
    (splitActs x y c d ↔ splitActs z w c d) →
    ∀ i j, splitActs x y i j ↔ splitActs z w i j

theorem swapped :
    diagnostic «rava» «rabbi-akiva» False True True False := by
  refine ⟨rfl,rfl,?_⟩
  intro x y z w h k
  unfold splitActs at *
  grind

theorem joint_cannot_replace (a b : Prop) :
    ¬diagnostic «rava» «rabbi-akiva» True True a b := by
  rintro ⟨_,_,h⟩
  by_cases ha : a
  · have e := h True False True True (by simp [splitActs]) (by simp [splitActs,ha]) False True
    simp [splitActs] at e
  · have e := h False True True True (by simp [splitActs]) (by simp [splitActs,ha]) True False
    simp [splitActs] at e

theorem necessary_day (a b c d : Prop) (h : diagnostic «rava» «rabbi-akiva» a b c d) :
    (a ∧ ¬b) ∨ (c ∧ ¬d) := by
  have f := h.2.2 False True True True
  unfold splitActs at f
  by_cases h1 : a ∧ ¬b
  · exact .inl h1
  · by_cases h2 : c ∧ ¬d
    · exact .inr h2
    · have e := f (by grind) (by grind) True False
      simp at e

end Talmud.PairedQuestions
