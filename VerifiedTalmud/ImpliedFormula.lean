import VerifiedTalmud.Catalog

namespace Talmud.ImpliedFormula
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:10:1.
MODELING: Compare explicit imprecation with the positive final formulas. Use the common explicit case and Meir’s and Judah’s divergent answers concerning the implicit form. Exclude the separate discussion of names. -/

def counts (p : Person) (explicitForm : Prop) :=
  explicitForm ∨ p=«rabbi-meir»

theorem separates (e : Prop) :
    (counts «rabbi-meir» e ∧ ¬counts «rabbi-yehudah-b-ilai» e) ↔ ¬e := by
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [counts,n]

theorem twoForms (a b : Prop) :
    (counts «rabbi-yehudah-b-ilai» a ↔ counts «rabbi-yehudah-b-ilai» b) ↔ (a ↔ b) := by
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [counts,n]

theorem lost :
    ¬∃ f : Prop → Prop, ∀ e, f (counts «rabbi-meir» e) ↔ counts «rabbi-yehudah-b-ilai» e := by
  rintro ⟨f,h⟩
  have a := h True
  have b := h False
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  simp [counts,n] at a b
  contradiction

end Talmud.ImpliedFormula
