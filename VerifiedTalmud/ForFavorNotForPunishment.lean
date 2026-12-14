import VerifiedTalmud.Catalog
/-! 60b:13. The second flag means the test would serve to punish. Rav Kahana son of Rav Natan gives this answer; he has no catalog entry. The first flag means those tested are Israel. For others, as in Midian, it may serve even to punish. -/
namespace Talmud.ForFavorNotForPunishment
open Catalog

def words : List String := ["ונעברינהו", "לפני", "הציץ", "אמר", "רב", "כהנא", "בריה", "דרב", "נתן", "(שמות", "כח,", "לח)", "לרצון", "להם", "כתיב", "לרצון", "ולא", "לפורענות", "אי", "הכי", "במדין", "נמי", "אמר", "רב", "אשי", "להם", "כתיב", "להם", "לרצון", "ולא", "לפורענות", "ולעובדי", "כוכבים", "אפילו", "לפורענות"]

abbrev usePlate (forIsrael wouldPunish : Bool) := !(forIsrael && wouldPunish)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 24).take 1 = ["אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 6 = ["לרצון", "להם", "כתיב", "לרצון", "ולא", "לפורענות"]) ∧
    (usePlate true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 8 = ["להם", "לרצון", "ולא", "לפורענות", "ולעובדי", "כוכבים", "אפילו", "לפורענות"]) ∧
    (usePlate i p = false ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.ForFavorNotForPunishment
