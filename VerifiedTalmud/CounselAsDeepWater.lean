import VerifiedTalmud.Catalog
/-! 53b:14. Separate the citation of Proverbs from the verse and take its first two words. The quoted half verse ends with counsel in a person’s heart. No identification of the person is assumed. -/
namespace Talmud.CounselAsDeepWater
open Catalog

def words : List String := ["קרי", "עליה", "רב", "יוסף", "(משלי", "כ,", "ה)", "מים", "עמוקים", "עצה", "בלב", "איש"]

abbrev verse := words.drop 7
abbrev imageWords := verse.take 2
abbrev subjectWords := verse.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["קרי", "עליה", "רב", "יוסף"] ∧
     (words.drop 7).take 5 = ["מים", "עמוקים", "עצה", "בלב", "איש"]) ∧
    (imageWords = ["מים","עמוקים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 3 = ["עצה", "בלב", "איש"]) ∧
    (subjectWords = ["עצה","בלב","איש"] ∧ imageWords ++ subjectWords = verse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CounselAsDeepWater
