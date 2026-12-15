import VerifiedTalmud.Catalog
/-! 8b:1. Assume one mourner and count all other eligible participants. Use three for the meal quorum in the aligned reading. Rabbi Yohanan’s exclusion applies to the line of comforters. Count ten apart from the mourner. -/
namespace Talmud.CountingAMournerInTwoQuorums
open Catalog

def words : List String := ["כי", "תניא", "ההיא", "בברכת", "המזון", "כי", "קאמר", "רבי", "יוחנן", "בשורה"]

abbrev grace (others : Nat) := 3 ≤ others + 1
abbrev line (others : Nat) := 10 ≤ others

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["כי", "תניא", "ההיא", "בברכת", "המזון"]) ∧
    ((grace n ∧ n < 3) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold grace; omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["כי", "קאמר", "רבי", "יוחנן", "בשורה"]) ∧
    ((10 ≤ n+1 ∧ ¬ line n) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold line; omega

end Talmud.CountingAMournerInTwoQuorums
