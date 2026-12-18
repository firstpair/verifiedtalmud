import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:18. The interpretation joins the endpoints of righteousness for Abraham, Aaron and Moses and of humility for David. Merely agreeing at both endpoints would be too weak if the trait were absent at both. Given humility in youth, the endpoint test for David reduces to his humility as king. The objects of deference are described differently in the two clauses. -/
namespace Talmud.ContinuityInTheThreeVerses
open Catalog

def words : List String := ["(דברי", "הימים", "א", "א,", "כז)", "אברם", "הוא", "אברהם", "הוא", "בצדקו", "מתחילתו", "ועד", "סופו", "(שמות", "ו,", "כו)", "הוא", "אהרן", "ומשה", "הן", "בצדקן", "מתחילתן", "ועד", "סופן", "(שמואל", "א", "יז,", "יד)", "ודוד", "הוא", "הקטן", "הוא", "בקטנותו", "מתחילתו", "עד", "סופו", "כשם", "שבקטנותו", "הקטין", "עצמו", "אצל", "מי", "שגדול", "ממנו", "בתורה", "כך", "במלכותו", "הקטין", "עצמו", "אצל", "מי", "שגדול", "ממנו", "בחכמה"]

def preserved (early late : Bool) := early && late

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 7).take 1 = ["אברהם"]) else
  if p = «aaron» then decide ((words.drop 17).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["ומשה"]) else
  if p = «king-david» then decide ((words.drop 28).take 1 = ["ודוד"]) else
  false


def participant (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 24).take 1 = ["(שמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «samuel-(prophet)» = true) ∧
    ((inPassage «abraham» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 5).take 8 = ["אברם", "הוא", "אברהם", "הוא", "בצדקו", "מתחילתו", "ועד", "סופו"] ∧
     (words.drop 16).take 8 = ["הוא", "אהרן", "ומשה", "הן", "בצדקן", "מתחילתן", "ועד", "סופן"] ∧
     (words.drop 28).take 3 = ["ודוד", "הוא", "הקטן"]) ∧
    (preserved a b = true ↔ a = b ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (k : Bool) :
    (participant «samuel-(prophet)» = true) ∧
    ((inPassage «abraham» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 36).take 9 = ["כשם", "שבקטנותו", "הקטין", "עצמו", "אצל", "מי", "שגדול", "ממנו", "בתורה"] ∧
     (words.drop 45).take 9 = ["כך", "במלכותו", "הקטין", "עצמו", "אצל", "מי", "שגדול", "ממנו", "בחכמה"]) ∧
    (preserved true k = k ∧ preserved false k = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ContinuityInTheThreeVerses
