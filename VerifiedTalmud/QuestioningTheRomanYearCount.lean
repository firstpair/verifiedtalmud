import VerifiedTalmud.Catalog
/-! 8b:19. Read the numeral as one hundred and eighty. The following interrogative challenges its exclusivity. Follow the aligned identification of Rabbi Yosei the Great. His teaching continues beyond this paragraph. -/
namespace Talmud.QuestioningTheRomanYearCount
open Catalog

def words : List String := ["מאה", "ושמנים", "ותו", "לא", "והתני", "רבי", "יוסי", "ברבי"]

abbrev proposedYears : Nat := 100 + 80
abbrev challenge := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["מאה", "ושמנים", "ותו", "לא"]) ∧
    (proposedYears = 180 ∧ challenge.take 2 = ["ותו","לא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 4 = ["והתני", "רבי", "יוסי", "ברבי"]) ∧
    (challenge.drop 2 = ["והתני","רבי","יוסי","ברבי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QuestioningTheRomanYearCount
