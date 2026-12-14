import VerifiedTalmud.Catalog
/-! 5a:11–12. The first flag marks produce of the same kind, the second that teruma was separated. The verse repeats “first part,” giving a first part for each kind, so here it does not take effect. The first flag marks Abaye’s view, the second a repeated verse. -/
namespace Talmud.TerumaFromAnotherKindAbaye
open Catalog

def paragraph11 : List String := ["והרי", "ממין", "על", "שאינו", "מינו", "דאמר", "רחמנא", "(במדבר", "יח,", "יב)", "כל", "חלב", "יצהר", "ליתן", "חלב", "לזה", "וחלב", "לזה", "ותנן", "אין", "תורמין", "ממין", "על", "שאינו", "מינו", "ואם", "תרם", "אין", "תרומתו", "תרומה", "אלמא", "לא", "מהני", "תיובתא", "דאביי"]
def paragraph12 : List String := ["אמר", "לך", "אביי", "שאני", "התם", "דאמר", "קרא", "(במדבר", "יח,", "יב)", "ראשיתם", "ראשית", "לזה", "וראשית", "לזה", "וכן", "אמר", "ר'", "אילעא", "ראשית"]

def words : List String := paragraph11 ++ paragraph12
abbrev validTeruma (sameKind separated : Bool) := separated && sameKind
abbrev transgressionEffective (abayeView repeatedVerse : Bool) := abayeView && !repeatedVerse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 35).take 3 = ["אמר", "לך", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 11 = ["אין", "תורמין", "ממין", "על", "שאינו", "מינו", "ואם", "תרם", "אין", "תרומתו", "תרומה"]) ∧
    (validTeruma false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 38).take 4 = ["שאני", "התם", "דאמר", "קרא"]) ∧
    (transgressionEffective true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TerumaFromAnotherKindAbaye
