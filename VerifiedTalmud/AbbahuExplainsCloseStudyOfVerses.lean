import VerifiedTalmud.Catalog
/-! 4a:13. The preceding dialogue and aligned translation identify the speaker. He attributes his group’s practice to frequent debate with his interlocutors. The flag concerns the particular intensity of scriptural study in his reply about the Babylonian scholars. -/
namespace Talmud.AbbahuExplainsCloseStudyOfVerses
open Catalog

def words : List String := ["אמרו", "ליה", "מ\"ש", "אתון", "דידעיתון", "אמר", "להו", "אנן", "דשכיחינן", "גביכון", "רמינן", "אנפשין", "ומעיינן", "אינהו", "לא", "מעייני"]

abbrev report516 (inLand : Bool) := if inLand then ("frequent debate",true) else ("no such pressure",false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 2 = ["אמר", "להו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 5).take 8 = ["אמר", "להו", "אנן", "דשכיחינן", "גביכון", "רמינן", "אנפשין", "ומעיינן"]) ∧
    (report516 true = ("frequent debate",true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 10).take 6 = ["רמינן", "אנפשין", "ומעיינן", "אינהו", "לא", "מעייני"]) ∧
    ((report516 l).2 = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AbbahuExplainsCloseStudyOfVerses
