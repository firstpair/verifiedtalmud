import VerifiedTalmud.Catalog
/-! 53b:4. The reported rule of Rabbi Meir for two acts and three positions in the sequence. -/
namespace Talmud.SequenceAndLaterActs
open Catalog

def words : List String := ["בזמן", "שהיא", "וכו':", "מתניתין", "דלא", "כי", "האי", "תנא", "דתניא", "אבא", "יוסי", "בן", "יוחנן", "איש", "ירושלים", "אומר", "משום", "רבי", "מאיר", "אחת", "בעילה", "ואחת", "חליצה", "בתחלה", "אין", "אחריה", "כלום", "באמצע", "ובסוף", "יש", "אחריה", "כלום"]

inductive Stage where | first | middle | last deriving DecidableEq
def laterEffect (_halitza : Bool) (stage : Stage) := decide (stage ≠ .first)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["משום", "רבי", "מאיר"]) else
  false

theorem uniform (s : Stage) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 4 = ["אחת", "בעילה", "ואחת", "חליצה"]) ∧
    (laterEffect true s = laterEffect false s) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem onlyFirst (h : Bool) (s : Stage) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 4 = ["בתחלה", "אין", "אחריה", "כלום"] ∧
     (words.drop 27).take 5 = ["באמצע", "ובסוף", "יש", "אחריה", "כלום"]) ∧
    (laterEffect h s = false ↔ s = .first) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.SequenceAndLaterActs
