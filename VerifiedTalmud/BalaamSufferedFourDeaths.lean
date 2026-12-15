import VerifiedTalmud.Catalog
/-! 106b:1. Rav: four, every kind the court imposes; the flags are the four kinds. Stoning, burning, the sword and strangling; with the sword and strangling alone he would have suffered only two. -/
namespace Talmud.BalaamSufferedFourDeaths
open Catalog

def words : List String := ["(יהושע", "יג,", "כב)", "הרגו", "בני", "ישראל", "[בחרב]", "אל", "חלליהם", "אמר", "רב", "שקיימו", "בו", "ארבע", "מיתות", "סקילה", "ושריפה", "הרג", "וחנק"]

abbrev executions (stoning burning sword strangling : Bool) : Nat := (if stoning then 1 else 0) + (if burning then 1 else 0) + (if sword then 1 else 0) + (if strangling then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["שקיימו", "בו", "ארבע", "מיתות"]) ∧
    (executions true true true true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 15).take 4 = ["סקילה", "ושריפה", "הרג", "וחנק"]) ∧
    (executions a b true true ≥ 2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BalaamSufferedFourDeaths
