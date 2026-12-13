import VerifiedTalmud.Catalog

namespace Talmud.PairOfTrees
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 5:2:1.
MODELING: Restrict to a single sale of two or three trees on another’s land. Treat three as the common case. The subsequent clauses about growth and death are read under the anonymous distinction only. -/

inductive Lot where | two | three
open Lot
def land (p : Person) (x : Lot) := x = three ∨ p = «rabbi-meir»
def base (x : Lot) := x = three

theorem added (x : Lot) :
    (land «rabbi-meir» x ∧ ¬base x) ↔ x = two := by
  cases x <;> simp [land,base]

theorem identification (x y : Lot) :
    ((base x ↔ base y) ∧ (land «rabbi-meir» x ↔ land «rabbi-meir» y))
      ↔ x = y := by
  cases x <;> cases y <;> simp [base,land]

theorem noRecovery :
    ¬ ∃ f : Prop → Prop, ∀ x, f (land «rabbi-meir» x) ↔ base x := by
  rintro ⟨f,h⟩
  have a := h two
  have b := h three
  simp [base,land] at a b
  contradiction

end Talmud.PairOfTrees
