import VerifiedTalmud.Catalog
/-! 36b:6. Two containers and the order of operations. -/
namespace Talmud.ReturnWithWater
open Catalog

def words : List String := ["אמר", "שמואל", "גרף", "של", "רעי", "ועביט", "של", "מימי", "רגלים", "מותר", "להוציאן", "לאשפה", "וכשהוא", "מחזירו", "נותן", "בו", "מים", "ומחזירו"]

inductive Step where | remove | water | bringBack deriving DecidableEq
open Step
def permitted (p : Person) (s : List Step) :=
  p = «shmuel-(amora)» ∧ s <+: [remove,water,bringBack]
theorem both : permitted «shmuel-(amora)» [remove] ∧ permitted «shmuel-(amora)» [remove,water,bringBack] ∧
    words.drop 14 = ["נותן","בו","מים","ומחזירו"] := by
  simp [permitted, List.IsPrefix]
  all_goals first | decide | exact ⟨[water,bringBack],rfl⟩
theorem before (s : List Step) (h : permitted «shmuel-(amora)» s) (r : bringBack ∈ s) :
    water ∈ s := by
  obtain ⟨_,t,e⟩ := h
  match s with
  | [] => simp at r
  | [_] | [_,_] | _::_::_::_ => simp at e; grind

end Talmud.ReturnWithWater
