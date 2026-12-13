import VerifiedTalmud.Catalog
/-! 38b:21. In the proposed reconciliation, one who could have spoken is treated as having spoken. The sleeping person supplies the exception. For the awake person the proposed reading for the Sages already recognizes ability. Both accounts agree whether or not speech occurs. -/
namespace Talmud.SleepingAndSilentAcquisition
open Catalog

def words : List String := ["אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "יוחנן", "בן", "נורי", "אלא", "בישן", "דלא", "מצי", "אמר", "אבל", "בניעור", "דאי", "בעי", "למימר", "מצי", "אמר", "אע\"ג", "דלא", "אמר", "כמאן", "דאמר", "דמי"]

def counts (teacher : Person) (able spoke : Bool) := spoke || able || decide (teacher = «rabbi-yohanan-b-nuri»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 9).take 4 = ["דרבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (able : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 13).take 5 = ["אלא", "בישן", "דלא", "מצי", "אמר"] ∧
     (words.drop 19).take 6 = ["בניעור", "דאי", "בעי", "למימר", "מצי", "אמר"]) ∧
    (counts «rabbi-yohanan-b-nuri» able false ≠ (false || able) ↔ able = false) := by
  refine ⟨by decide, ?_⟩
  cases able <;> decide

theorem consequence (spoke : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 25).take 6 = ["אע\"ג", "דלא", "אמר", "כמאן", "דאמר", "דמי"]) ∧
    (counts «rabbi-yohanan-b-nuri» true spoke = (spoke || true) ∧ (spoke || true) = (false || true)) := by
  refine ⟨by decide, ?_⟩
  cases spoke <;> decide

end Talmud.SleepingAndSilentAcquisition
