import VerifiedTalmud.Catalog
/-! 18a:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.KingsWidowPrecedent
open Catalog

def words : List String := ["ואין", "נושאין", "אלמנתו", "ר'", "יהודה", "אומר", "נושא", "המלך", "אלמנתו", "של", "מלך", "שכן", "מצינו", "בדוד", "שנשא", "אלמנתו", "של", "שאול", "שנאמר", "(שמואל", "ב", "יב,", "ח)", "ואתנה", "לך", "את", "בית", "אדוניך", "ואת", "נשי", "אדוניך", "בחיקך:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehudah-b-ilai» then atWords ["ר'", "יהודה"] else
  if p = «king-david» then atWords ["בדוד"] else
  if p = «king-saul» then atWords ["שאול"] else
  []

theorem exception :
    witness «rabbi-yehudah-b-ilai» = [3] ∧
    atWords ["אלמנתו"] = [2, 8, 15] ∧
    atWords ["נושא", "המלך", "אלמנתו", "של", "מלך"] = [6] := by decide

theorem precedent :
    witness «rabbi-yehudah-b-ilai» = [3] ∧
    witness «king-david» = [13] ∧
    witness «king-saul» = [17] ∧
    atWords ["בדוד", "שנשא", "אלמנתו", "של", "שאול"] = [13] ∧
    atWords ["נשי", "אדוניך", "בחיקך:"] = [29] := by decide

end Talmud.KingsWidowPrecedent
