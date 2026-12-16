import VerifiedTalmud.Catalog
/-! 83a:2–5. The earlier answer limits liability to a warning. Inclusion in the later list of those liable to death at the hand of Heaven contradicts that limitation for impure service. Allow different cases to have different consequences. The warning-only interpretation for this case conflicts with its own listing regardless of the other case. -/
namespace Talmud.TheExplicitRefutationAboutImpureService
open Catalog

def paragraph2 : List String := ["הא", "מקטר", "חייב", "מאי", "לאו", "מיתה", "לא", "באזהרה"]
def paragraph3 : List String := ["אלא", "זר", "נמי", "לאזהרה", "והכתיב", "(במדבר", "יח,", "ז)", "והזר", "הקרב", "יומת", "הא", "כדאיתא", "והא", "כדאיתא"]
def paragraph4 : List String := ["מכלל", "דיוצק", "ובולל", "לאו", "נמי", "לא", "והתניא", "אזהרה", "ליוצק", "ובולל", "מניין", "ת\"ל", "(ויקרא", "כא,", "ו)", "קדושים", "יהיו", "ולא", "יחללו", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]
def paragraph5 : List String := ["מיתיבי", "ואלו", "הן", "שבמיתה", "טמא", "ששימש", "תיובתא:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev fitsList113 (warningOnly listed : Bool) := !(warningOnly && listed)

theorem textualCase (w : Bool) :
    ((words.drop 0).take 8 = ["הא", "מקטר", "חייב", "מאי", "לאו", "מיתה", "לא", "באזהרה"] ∧
     (words.drop 47).take 6 = ["ואלו", "הן", "שבמיתה", "טמא", "ששימש", "תיובתא:"]) ∧
    (fitsList113 w true = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (listed : Bool) :
    ((words.drop 19).take 4 = ["הא", "כדאיתא", "והא", "כדאיתא"] ∧
     (words.drop 47).take 5 = ["ואלו", "הן", "שבמיתה", "טמא", "ששימש"]) ∧
    (fitsList113 true listed = false ↔ listed = true) := by
  refine ⟨by decide, ?_⟩
  cases listed <;> decide

end Talmud.TheExplicitRefutationAboutImpureService
