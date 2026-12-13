import VerifiedTalmud.Catalog

namespace Talmud.ConflictingTestimony
open Catalog
set_option autoImplicit false

/-! Admission of the relevant act, denial of impurity. Compare exactly
one and two witnesses. Rabbi Ammi is a reader of the Rabbis' rationale. -/
inductive Evidence where | one | two deriving DecidableEq
def exempts (speaker : Person) (ev : Evidence) (priorDay : Prop) :=
  ev = .one ∨ speaker = «rabbi-yehudah-b-ilai» ∨
    speaker = «rabbi-ammi» ∧ priorDay

theorem ammi_meir (ev : Evidence) (old : Prop) :
    (exempts «rabbi-ammi» ev old ∧ ¬exempts «rabbi-meir» ev old) ↔
      ev = .two ∧ old := by
  cases ev <;> simp [exempts,show «rabbi-ammi» ≠ «rabbi-yehudah-b-ilai» by decide,
    show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide,
    show «rabbi-meir» ≠ «rabbi-ammi» by decide]

theorem ammi_yehuda (ev : Evidence) (old : Prop) :
    (exempts «rabbi-yehudah-b-ilai» ev old ∧ ¬exempts «rabbi-ammi» ev old) ↔
      ev = .two ∧ ¬old := by
  cases ev <;> simp [exempts,show «rabbi-ammi» ≠ «rabbi-yehudah-b-ilai» by decide]

theorem sharp_divide (ev : Evidence) (old : Prop) :
    (exempts «rabbi-meir» ev old ↔ exempts «rabbi-yehudah-b-ilai» ev old)
      ↔ ev = .one := by
  simp [exempts,show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide,
    show «rabbi-meir» ≠ «rabbi-ammi» by decide]

theorem counts_insufficient :
    ¬∃ test : Evidence → Prop, ∀ ev old, test ev ↔ exempts «rabbi-ammi» ev old := by
  rintro ⟨test,h⟩
  have a := h .two True
  have b := h .two False
  simp [exempts,show «rabbi-ammi» ≠ «rabbi-yehudah-b-ilai» by decide] at a b
  exact b a

end Talmud.ConflictingTestimony
