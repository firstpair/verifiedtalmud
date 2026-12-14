import VerifiedTalmud.Catalog
/-! 106b:10. In the first clause two are exempt when one could have locked it alone, and liable when one could not; the flag records whether one person could lock it. He exempts them, since he holds that two who perform one labor are never liable; ר"ש in this mishna is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.DeerLockedByTwo
open Catalog

def words : List String := ["מתני׳", "צבי", "שנכנס", "לבית", "ונעל", "אחד", "בפניו", "חייב", "נעלו", "שנים", "פטורין", "לא", "יכול", "אחד", "לנעול", "ונעלו", "שנים", "חייבין", "ור\"ש", "פוטר:"]

abbrev liable (oneCould : Bool) (lockers : Nat) : Bool := lockers == 1 || (!oneCould && lockers == 2)
abbrev liableShimon (oneCould : Bool) (lockers : Nat) : Bool := lockers == 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 2 = ["ור\"ש", "פוטר:"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 10 = ["נעלו", "שנים", "פטורין", "לא", "יכול", "אחד", "לנעול", "ונעלו", "שנים", "חייבין"]) ∧
    (liable c 2 = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 2 = ["ור\"ש", "פוטר:"]) ∧
    (liableShimon c 2 = false ∧ liable false 2 = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DeerLockedByTwo
