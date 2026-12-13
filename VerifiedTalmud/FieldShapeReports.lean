import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 7:4:2. Huna, Yehuda and Yirmeyah give three views about the shape of half a field without explicit allocation.
MODEL: The three views are represented by distinct speakers. No geometric translation of pandur is assumed.
-/
namespace Talmud.FieldShapeReports
open Catalog

def allocation (a b c x y z : Person) :=
  x≠y ∧ x≠z ∧ y≠z ∧ (∀ p, p=x ∨ p=y ∨ p=z ↔ p=a ∨ p=b ∨ p=c)

theorem ambiguous :
    ∃ x y z, allocation «rav-huna» «rav-yehudah-b-yechezkel» «rabbi-yirmeyah» x y z ∧ allocation «rav-huna» «rav-yehudah-b-yechezkel» «rabbi-yirmeyah» y x z ∧ x≠y := by
  refine ⟨«rav-huna»,«rav-yehudah-b-yechezkel»,«rabbi-yirmeyah»,?_,?_,by decide⟩ <;> simp [allocation,«rav-huna»,«rav-yehudah-b-yechezkel»,«rabbi-yirmeyah»] <;> grind

theorem forced (x y z : Person) (h : allocation «rav-huna» «rav-yehudah-b-yechezkel» «rabbi-yirmeyah» x y z) (a : x≠«rav-huna») (b : y≠«rav-huna») :
    z=«rav-huna» := by
  have w := (h.2.2.2 «rav-huna»).mpr (Or.inl rfl); grind

end Talmud.FieldShapeReports
