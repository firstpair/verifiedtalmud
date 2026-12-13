import VerifiedTalmud.Catalog
/-! 59b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AbrahamCovenantScope
open Catalog

def words : List String := ["אי", "בעית", "אימא", "מילה", "מעיקר'", "לאברהם", "הוא", "דקא", "מזהר", "ליה", "רחמנא", "ואתה", "את", "בריתי", "תשמור", "אתה", "וזרעך", "אחריך", "לדורותם", "אתה", "וזרעך", "אין", "איניש", "אחרינא", "לא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abraham» then atWords ["לאברהם"] else
  []

theorem premise :
    witness «abraham» = [5] ∧
    atWords ["אי", "בעית", "אימא"] = [0] ∧
    atWords ["לאברהם", "הוא", "דקא", "מזהר", "ליה", "רחמנא"] = [5] := by decide

theorem analysis :
    witness «abraham» = [5] ∧
    atWords ["אתה", "וזרעך"] = [15, 19] ∧
    atWords ["אתה", "וזרעך", "אין", "איניש", "אחרינא", "לא"] = [19] := by decide

end Talmud.AbrahamCovenantScope
