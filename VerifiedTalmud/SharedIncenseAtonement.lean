import VerifiedTalmud.Catalog
/-! 44a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SharedIncenseAtonement
open Catalog

def words : List String := ["אמר", "מר", "אין", "לי", "אלא", "בשעת", "הקטרה", "מאי", "משמע", "אמר", "רבא", "וכן", "א\"ר", "יצחק", "בר", "אבדימי", "וכן", "א\"ר", "אלעזר", "אמר", "קרא", "(ויקרא", "טז,", "יז)", "וכפר", "בעדו", "ובעד", "ביתו", "ובעד", "כל", "קהל", "ישראל", "איזהו", "כפרה", "ששוה", "לו", "ולביתו", "ולאחיו", "הכהנים", "ולכל", "קהל", "ישראל", "הוי", "אומר", "זה", "הקטרת", "הקטורת"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rabbi-elazar-b-pedat» then atWords ["אלעזר"] else
  []

theorem parallel :
    witness «rava» = [10] ∧
    witness «rabbi-elazar-b-pedat» = [18] ∧
    atWords ["וכן", "א\"ר"] = [11, 16] ∧
    atWords ["קהל", "ישראל"] = [30, 40] := by decide

theorem conclusion :
    witness «rava» = [10] ∧
    witness «rabbi-elazar-b-pedat» = [18] ∧
    atWords ["לו", "ולביתו", "ולאחיו", "הכהנים", "ולכל", "קהל", "ישראל"] = [35] ∧
    atWords ["הוי", "אומר", "זה", "הקטרת", "הקטורת"] = [42] := by decide

end Talmud.SharedIncenseAtonement
