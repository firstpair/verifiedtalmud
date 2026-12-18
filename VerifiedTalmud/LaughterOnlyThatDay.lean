import VerifiedTalmud.Catalog
/-! 3b:2. The flag says whether it is that day of reckoning. There is laughter only on that day. -/
namespace Talmud.LaughterOnlyThatDay
open Catalog

def words : List String := ["מיד", "הקב\"ה", "יושב", "ומשחק", "עליהן", "שנאמר", "(תהלים", "ב,", "ד)", "יושב", "בשמים", "ישחק", "וגו'", "א\"ר", "יצחק", "אין", "שחוק", "לפני", "הקב\"ה", "אלא", "אותו", "היום", "בלבד"]

abbrev laughs2483 (thatDay : Bool) : Bool := thatDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 13).take 2 = ["א\"ר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 5 = ["מיד", "הקב\"ה", "יושב", "ומשחק", "עליהן"]) ∧
    (laughs2483 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 15).take 8 = ["אין", "שחוק", "לפני", "הקב\"ה", "אלא", "אותו", "היום", "בלבד"]) ∧
    (laughs2483 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaughterOnlyThatDay
