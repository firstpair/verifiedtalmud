import VerifiedTalmud.Catalog

namespace Talmud.OliveWreath
open Catalog
set_option autoImplicit false

/- Partial datasets of named materials. Absence from a list is not
   evidence of permission. The practice concerns olive branches. -/
inductive Material where
  | salt | sulfur | olive
  deriving DecidableEq
open Material

def reports (source : Person) (first second : Material → Prop) :=
  source = «rav» ∧ first salt ∧ first sulfur ∧ second salt ∧ second olive

def occasion (wearer : Person) (disapproved : Material → Prop) :=
  wearer = «rav-jeremiah-of-ibeb» ∧ disapproved olive

theorem independent (a b : Prop) :
    ∃ x y, reports «rav» x y ∧ (x olive ↔ a) ∧ (y sulfur ↔ b) := by
  refine ⟨fun m => m ≠ olive ∨ a,fun m => m ≠ sulfur ∨ b,?_⟩
  simp [reports]

theorem included (x y : Material → Prop) (h : reports «rav» x y) :
    occasion «rav-jeremiah-of-ibeb» y ∧
    (occasion «rav-jeremiah-of-ibeb» x ↔ x olive) :=
  ⟨⟨rfl,h.2.2.2.2⟩,by simp [occasion]⟩

theorem no_exclusion :
    (∃ x y, reports «rav» x y ∧ ¬occasion «rav-jeremiah-of-ibeb» x) ∧
    (∃ x y, reports «rav» x y ∧ occasion «rav-jeremiah-of-ibeb» x) := by
  obtain ⟨x,y,h,a,_⟩ := independent False True
  obtain ⟨u,v,k,b,_⟩ := independent True True
  exact ⟨⟨x,y,h,fun m => a.mp m.2⟩,⟨u,v,k,rfl,b.mpr trivial⟩⟩

end Talmud.OliveWreath
