import VerifiedTalmud.Catalog
/-! 7a:23. The flag represents the bar on release for this found note. The aligned reading leaves the need for evidence in place however long custody lasts. -/
namespace Talmud.CustodyOfTheFoundNote
open Catalog

def words : List String := ["נפל", "ליד", "דיין", "לא", "יוציאו", "עולמית"]

abbrev withheld387 (proof : Bool) (_elapsed : Nat) := !proof

theorem textualCase (t : Nat) :
    ((words.drop 0).take 3 = ["נפל", "ליד", "דיין"]) ∧
    (withheld387 false t = true) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (t d : Nat) :
    ((words.drop 3).take 3 = ["לא", "יוציאו", "עולמית"]) ∧
    (withheld387 false (t+d) = withheld387 false t) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.CustodyOfTheFoundNote
