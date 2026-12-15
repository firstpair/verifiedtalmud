import VerifiedTalmud.Catalog
/-! 52b:20. The two-word name belongs to the questioner. The prefixed final word names the addressee. No numbered Kahana is selected. The final three words identify the two roles. The subject of the question and the reply follow on 53a. -/
namespace Talmud.KahanaPutsTheQuestionToRav
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "כהנא", "מרב"]

abbrev asker := (words.drop 2).take 2
abbrev addressee := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 1 = ["מרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["בעא", "מיניה", "רב", "כהנא", "מרב"]) ∧
    (asker = ["רב","כהנא"] ∧ addressee = ["מרב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 2).take 3 = ["רב", "כהנא", "מרב"]) ∧
    (asker ++ addressee = words.drop 2 ∧ addressee.drop 1 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KahanaPutsTheQuestionToRav
