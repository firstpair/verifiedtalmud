import VerifiedTalmud.Catalog
/-! 36b:15. The paragraph names the asker and the one asked; the content of the contradiction is in the next, uncited paragraph. The flags mark two sources and a conflict between them. רמי introduces a contradiction, which needs both. -/
namespace Talmud.ContradictionRaisedBeforeRavYosef
open Catalog

def words : List String := ["רמי", "ליה", "רב", "פפא", "בר", "שמואל", "לרב", "יוסף"]

abbrev raisedBefore (p : Person) : Option Person := if p = «rav-pappa-b-shmuel» then some «rav-yosef-b-chiyya» else none
abbrev contradiction (twoSources conflict : Bool) : Bool := twoSources && conflict

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa-b-shmuel» then decide ((words.drop 2).take 4 = ["רב", "פפא", "בר", "שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa-b-shmuel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 6 = ["רמי", "ליה", "רב", "פפא", "בר", "שמואל"]) ∧
    (raisedBefore «rav-pappa-b-shmuel» = some «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t c : Bool) :
    (inPassage «rav-pappa-b-shmuel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 2 = ["רמי", "ליה"]) ∧
    (contradiction t c = true ↔ t = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.ContradictionRaisedBeforeRavYosef
