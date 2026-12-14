import VerifiedTalmud.Catalog
/-! 104a:1. The phrase names Ammon and Moab as nations. The flags mark each of them. Count Ammon and Moab once each. -/
namespace Talmud.AmmonAndMoabSource
open Catalog

def words : List String := ["מעמון", "ומואב"]

abbrev fromEither (ammon moab : Bool) := ammon || moab

theorem textualCase (a m : Bool) :
    ((words.drop 0).take 2 = ["מעמון", "ומואב"]) ∧
    (fromEither a m = false ↔ a = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem consequence (ammon moab : Nat) :
    ((words.drop 1).take 1 = ["ומואב"]) ∧
    (ammon = 1 → moab = 1 → ammon + moab = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AmmonAndMoabSource
