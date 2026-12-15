import VerifiedTalmud.Catalog
/-! 28b:19. Count the phrases as a group without assigning a specific condition to each phrase. Count how many phrases here supply independent grounds under each reading, without deciding eligibility from other verses. -/
namespace Talmud.RepeatedFromAndTheSchoolOfIshmael
open Catalog

def words : List String := ["ות\"ק", "דאפקינהו", "להני", "קראי", "לרובע", "ונרבע", "חולה", "זקן", "ומזוהם", "מנא", "ליה", "נפקא", "ליה", "מן", "הצאן", "מן", "הכבשים", "ומן", "העזים", "ולתנא", "דבי", "ר'", "ישמעאל", "אורחיה", "דקרא", "לאישתעויי", "הכי"]

abbrev school := «rabbi-yishmael-b-elisha»
abbrev grounds (ordinary : Bool) := if ordinary then 0 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 5 = ["חולה", "זקן", "ומזוהם", "מנא", "ליה"] ∧
     (words.drop 13).take 6 = ["מן", "הצאן", "מן", "הכבשים", "ומן", "העזים"]) ∧
    (grounds false = [1,2,3].length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 8 = ["ולתנא", "דבי", "ר'", "ישמעאל", "אורחיה", "דקרא", "לאישתעויי", "הכי"]) ∧
    (school = «rabbi-yishmael-b-elisha» ∧ grounds true < grounds false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedFromAndTheSchoolOfIshmael
