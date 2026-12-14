import VerifiedTalmud.Catalog
/-! 30a:14. The first flag marks pure dough as the source and the second that the two doughs are joined, as taking from what is adjacent requires. The first flag marks a bridge piece smaller than an egg-bulk and the second that it lies between them. Less than an egg-bulk does not transmit impurity to the pure dough. -/
namespace Talmud.ChallahFromPureForImpure
open Catalog

def words : List String := ["ר'", "אליעזר", "דתנן", "ר\"א", "אומר", "חלה", "ניטלת", "מן", "הטהורה", "על", "הטמאה", "כיצד", "שתי", "עיסות", "אחת", "טהורה", "ואחת", "טמאה", "נוטל", "כדי", "חלה", "מעיסה", "שלא", "הורמה", "חלתה", "ונותן", "פחות", "מכביצה", "באמצע", "כדי", "ליטול", "מן", "המוקף"]

abbrev fromPure (pureSource joined : Bool) := pureSource && joined
abbrev bridgeOk (lessThanEgg between : Bool) := lessThanEgg && between

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p j : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["חלה", "ניטלת", "מן", "הטהורה", "על", "הטמאה"]) ∧
    (fromPure p j = true ↔ p = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases j <;> decide

theorem consequence (l b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 8 = ["ונותן", "פחות", "מכביצה", "באמצע", "כדי", "ליטול", "מן", "המוקף"]) ∧
    (bridgeOk l b = true ↔ l = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

end Talmud.ChallahFromPureForImpure
