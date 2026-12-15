import VerifiedTalmud.Catalog
/-! 73b:14. The first flag marks a family with a presumption of fitness, the second that a second challenger joins. Rabbi Yoḥanan’s rule that a challenge needs two applies where there is a presumption of fitness, so the challenge counts only with the second. The flags are as before. Where there is no presumption of fitness, even one challenger is believed. -/
namespace Talmud.OneChallengerWithoutPresumptionOfFitness
open Catalog

def words : List String := ["ואיבעית", "אימא", "לעולם", "אימא", "לך", "ערער", "חד", "וכי", "אמר", "רבי", "יוחנן", "אין", "ערער", "פחות", "משנים", "הני", "מילי", "היכא", "דאיתא", "חזקה", "דכשרות", "אבל", "היכא", "דליכא", "חזקה", "דכשרות", "חד", "נמי", "מהימן"]

abbrev challengeCounts (presumedFit secondChallenger : Bool) : Bool := !presumedFit || secondChallenger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["אין", "ערער", "פחות", "משנים"]) ∧
    (challengeCounts true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 8 = ["אבל", "היכא", "דליכא", "חזקה", "דכשרות", "חד", "נמי", "מהימן"]) ∧
    (challengeCounts false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OneChallengerWithoutPresumptionOfFitness
