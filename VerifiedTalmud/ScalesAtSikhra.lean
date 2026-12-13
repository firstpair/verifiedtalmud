import VerifiedTalmud.Catalog
/-! 40a:6. DISPUTE A scale may come from the present cargo or from another source. Model the competing evidentiary standards for the reported setting only. -/
namespace Talmud.ScalesAtSikhra
open Catalog

def seen (cargo other : Bool) := cargo || other
abbrev sufficient (p : Person) (cargo other : Bool) :=
  (p = «rav-huna-b-chinana» ∧ seen cargo other = true) ∨
  (p = «rava» ∧ seen cargo other = true ∧ ∀ a b, seen a b = true → a = true)

theorem indistinguishable : seen true false = seen false true ∧
    sufficient «rav-huna-b-chinana» true false ∧ sufficient «rav-huna-b-chinana» false true := by decide

theorem objection (x y : Bool) (h : seen x y = true) :
    sufficient «rav-huna-b-chinana» x y ∧ ¬sufficient «rava» x y := by
  refine ⟨.inl ⟨rfl,h⟩,?_⟩
  rintro (⟨e,_⟩ | ⟨_,_,all⟩)
  · exact (by decide : «rava» ≠ «rav-huna-b-chinana») e
  · have := all false true rfl
    contradiction

end Talmud.ScalesAtSikhra
