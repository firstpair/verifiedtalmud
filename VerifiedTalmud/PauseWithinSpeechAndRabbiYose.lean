import VerifiedTalmud.Catalog
/-! 73b:1–2. First flag: the second statement came within the time of an utterance; second: Rabbi Yose’s view. For him such a pause counts as continuous speech, so the retraction takes effect. First flag: Rabbi Meir’s view; second: two contradictory statements were made. The first statement holds: it is a substitute for a burnt offering. Rabbi Yose is taken as rabbi-yose-b-chalafta. -/
namespace Talmud.PauseWithinSpeechAndRabbiYose
open Catalog

def paragraph1 : List String := ["לאו", "כדיבור", "דמי", "ורבי", "יוסי", "סבר", "תוך", "כדי", "דיבור", "כדיבור", "דמי"]
def paragraph2 : List String := ["וסבר", "ר'", "יוסי", "תוך", "כדי", "דיבור", "כדיבור", "דמי", "והתנן", "הרי", "זו", "תמורת", "עולה", "תמורת", "שלמים", "הרי", "זו", "תמורת", "עולה", "דברי", "ר\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev retractionCounts (withinUtterance yoseView : Bool) : Bool := withinUtterance && yoseView
abbrev firstHolds (meirView twoStatements : Bool) : Bool := meirView && twoStatements

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["ורבי", "יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 31).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 8 = ["ורבי", "יוסי", "סבר", "תוך", "כדי", "דיבור", "כדיבור", "דמי"]) ∧
    (retractionCounts true true = true ∧ retractionCounts false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 5 = ["הרי", "זו", "תמורת", "עולה", "דברי"]) ∧
    (firstHolds true true = true ∧ firstHolds false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PauseWithinSpeechAndRabbiYose
