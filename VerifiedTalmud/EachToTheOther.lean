import VerifiedTalmud.Catalog
/-! 127b:1. One party to the other. Mutually. -/
namespace Talmud.EachToTheOther
open Catalog

def words : List String := ["זה", "לזה"]

abbrev mutual2983 (a b : Nat) : Bool := a != b

theorem textualCase  :
    ((words.drop 0).take 1 = ["זה"]) ∧
    (mutual2983 0 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["לזה"]) ∧
    (mutual2983 1 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EachToTheOther
