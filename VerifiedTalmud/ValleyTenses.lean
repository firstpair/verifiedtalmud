import VerifiedTalmud.Catalog
/-! 46b:4. SOURCE Rava construes the disagreement as concerning past use. Future sowing excluded on both readings. -/
namespace Talmud.ValleyTenses
open Catalog

def compatible (teacher : Person) (past future : Prop) :=
  ¬ future ∧ (teacher = «rabbi-yoshiah» → ¬ past)

theorem separation (p f : Prop) : compatible «rabbi-yonatan» p f ∧ ¬ compatible «rabbi-yoshiah» p f ↔ p ∧ ¬ f := by
  have n : «rabbi-yonatan» ≠ «rabbi-yoshiah» := by decide
  simp [compatible,n]
  grind

theorem noException (p : Prop) : ¬ compatible «rabbi-yonatan» p True ∧ ¬ compatible «rabbi-yoshiah» p True := by
  simp [compatible]

theorem both (p f : Prop) :
    compatible «rabbi-yonatan» p f ∧ compatible «rabbi-yoshiah» p f ↔ ¬ p ∧ ¬ f := by
  simp [compatible]
  grind

end Talmud.ValleyTenses
