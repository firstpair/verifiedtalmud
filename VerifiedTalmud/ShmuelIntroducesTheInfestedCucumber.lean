import VerifiedTalmud.Catalog
/-! 67a:15. Separate the reporting formula from the cucumber and its infestation. The paragraph ends with the condition. Leave the consequence to the continuation. -/
namespace Talmud.ShmuelIntroducesTheInfestedCucumber
open Catalog

def words : List String := ["אמר", "שמואל", "קישות", "שהתליעה"]

abbrev speaker := «shmuel-(amora)»
abbrev subject := words.drop 2
abbrev ruling := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["אמר", "שמואל", "קישות", "שהתליעה"]) ∧
    (speaker = «shmuel-(amora)» ∧ subject = ["קישות","שהתליעה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 2 = ["קישות", "שהתליעה"]) ∧
    (subject.length = 2 ∧ ruling = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelIntroducesTheInfestedCucumber
