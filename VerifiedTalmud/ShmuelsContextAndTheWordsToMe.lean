import VerifiedTalmud.Catalog
/-! 5b:17–18. In Shmuel’s example the passing nazirite supplies the missing context. Only that cue is modeled for the abbreviated utterance. For the betrothal case the answer supplies the explicit words “to me.” Compare the two cues without importing the vow rule into betrothal. -/
namespace Talmud.ShmuelsContextAndTheWordsToMe
open Catalog

def paragraph17 : List String := ["והתנן", "האומר", "אהא", "הרי", "זה", "נזיר", "והוינן", "בה", "ודילמא", "אהא", "בתענית", "קאמר", "ואמר", "שמואל", "והוא", "שהיה", "נזיר", "עובר", "לפניו", "טעמא", "דנזיר", "עובר", "לפניו", "הא", "לאו", "הכי", "לא"]
def paragraph18 : List String := ["הכא", "במאי", "עסקינן", "דאמר", "לי", "אי", "הכי", "מאי", "קמ\"ל", "הני"]

def words : List String := paragraph17 ++ paragraph18
abbrev speaker := «shmuel-(amora)»
abbrev clear (nazir passing toMe : Bool) := if nazir then passing else toMe

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["ודילמא", "אהא", "בתענית", "קאמר"] ∧
     (words.drop 12).take 7 = ["ואמר", "שמואל", "והוא", "שהיה", "נזיר", "עובר", "לפניו"]) ∧
    (speaker = «shmuel-(amora)» ∧ clear true p t = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 5 = ["הכא", "במאי", "עסקינן", "דאמר", "לי"]) ∧
    (clear true p t ≠ clear false p t ↔ p ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.ShmuelsContextAndTheWordsToMe
