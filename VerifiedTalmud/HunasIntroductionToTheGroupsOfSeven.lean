import VerifiedTalmud.Catalog
/-! 66b:24. The list begins on Shabbat 67a. This side supplies the attribution alone. Count the eight groups on Shabbat 67a:1 as seven units each. This is a literary count only. -/
namespace Talmud.HunasIntroductionToTheGroupsOfSeven
open Catalog

def words : List String := ["אמר", "רב", "הונא"]

abbrev speaker := «rav-huna»
abbrev tally (groups : Nat) := groups * 7

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (speaker = «rav-huna» ∧ words.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (tally n = 56 ↔ n = 8) := by
  refine ⟨by decide, ?_⟩
  unfold tally
  omega

end Talmud.HunasIntroductionToTheGroupsOfSeven
