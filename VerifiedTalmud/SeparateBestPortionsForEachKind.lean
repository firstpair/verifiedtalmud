import VerifiedTalmud.Catalog
/-! 5a:13–15. In Rava’s counterfactual, repeated best already distinguishes the two kinds. Compare only derivability of separate duties for distinct kinds. The two reports differ on the consequence of omitting the term. -/
namespace Talmud.SeparateBestPortionsForEachKind
open Catalog

def paragraph13 : List String := ["ולרבא", "אי", "לאו", "דאמר", "רחמנא", "ראשית", "הוה", "אמינא", "(במדבר", "יח,", "יב)", "תירוש", "ויצהר", "דכתיב", "בהו", "חלב", "חלב", "דאין", "תורמין", "מזה", "על", "זה"]
def paragraph14 : List String := ["אבל", "תירוש", "ודגן", "דגן", "ודגן", "דחד", "חלב", "כתיב", "בהו", "כי", "תרים", "מהאי", "אהאי", "לא", "לקי", "כתב", "רחמנא", "ראשית", "ליתן", "חלב", "לזה", "וחלב", "לזה"]
def paragraph15 : List String := ["ל\"א", "הא", "תירוש", "ודגן", "דחד", "חלב", "כתיב", "בהו", "תרים", "מהאי", "אהאי", "כתב", "רחמנא", "ראשית"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev distinctDuty (firstTerm repeatedBest : Bool) := repeatedBest || firstTerm

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ולרבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["ולרבא", "אי", "לאו", "דאמר", "רחמנא", "ראשית"] ∧
     (words.drop 11).take 11 = ["תירוש", "ויצהר", "דכתיב", "בהו", "חלב", "חלב", "דאין", "תורמין", "מזה", "על", "זה"]) ∧
    (distinctDuty t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 9 = ["אבל", "תירוש", "ודגן", "דגן", "ודגן", "דחד", "חלב", "כתיב", "בהו"] ∧
     (words.drop 37).take 8 = ["כתב", "רחמנא", "ראשית", "ליתן", "חלב", "לזה", "וחלב", "לזה"]) ∧
    (distinctDuty true r ≠ distinctDuty false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SeparateBestPortionsForEachKind
