import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:14–16. The first flag marks a mark that spread over the whole, the second a garment rather than a person. Bareness within and without is stated for both a person and a garment, so a garment entirely covered is pure, as a person is. -/
namespace Talmud.SpreadOverTheWholeGarment
open Catalog

def paragraph14 : List String := ["בנגעי", "בגדים", "בפלוגתא", "דר'", "יונתן", "בן", "אבטולמוס", "ורבנן", "דתניא", "ר'", "יונתן", "בן", "אבטולמוס", "אומר", "מנין", "לפריחת", "בגדים", "שהיא", "טהורה"]
def paragraph15 : List String := ["נאמר", "(ויקרא", "י״ג:ל״ט)", "קרחת", "וגבחת", "בבגדים", "ונאמר", "קרחת", "וגבחת", "באדם"]
def paragraph16 : List String := ["מה", "להלן", "פרח", "בכולו", "טהור", "אף", "כאן", "נמי", "פרח", "בכולו", "טהור"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev pureMark (spreadOverAll _onGarment : Bool) := spreadOverAll

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-avtolemos» then decide ((words.drop 10).take 4 = ["יונתן", "בן", "אבטולמוס", "אומר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yonatan-b-avtolemos» = true ∧
     (words.drop 14).take 5 = ["מנין", "לפריחת", "בגדים", "שהיא", "טהורה"]) ∧
    (pureMark true g = true ∧ pureMark false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yonatan-b-avtolemos» = true ∧
     (words.drop 31).take 5 = ["פרח", "בכולו", "טהור", "אף", "כאן"]) ∧
    (pureMark true true = pureMark true false ∧ pureMark s true = pureMark s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpreadOverTheWholeGarment
