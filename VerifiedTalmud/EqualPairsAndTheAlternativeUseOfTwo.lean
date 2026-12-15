import VerifiedTalmud.Catalog
/-! 62b:9–12. Compare the initial supposition with the inclusion of unequal birds. Hold all other qualifications fixed. Track whether the term remains available once assigned to the directional teaching. Do not infer invalidity of an unequal pair. -/
namespace Talmud.EqualPairsAndTheAlternativeUseOfTwo
open Catalog

def paragraph9 : List String := ["טעמא", "דרבי", "רחמנא", "הא", "לא", "רבי", "רחמנא", "פסולות", "עכובא", "מנא", "לן", "סלקא", "דעתך", "אמינא", "תהיה", "כתיב"]
def paragraph10 : List String := ["והשתא", "דרבי", "רחמנא", "צפור", "תהיה", "למה", "לי", "לשאר", "הויתו", "של", "מצורע"]
def paragraph11 : List String := ["אי", "הכי", "גבי", "תמידין", "נמי", "נימא", "(שמות", "כט,", "לח)", "כבשים", "מיעוט", "כבשים", "שנים", "מה", "תלמוד", "לומר", "(במדבר", "כח,", "ג)", "שנים", "שיהיו", "שניהן", "שוין", "ומנין", "שאע\"פ", "שאין", "שניהן", "שוין", "כשירין", "תלמוד", "לומר", "כבש", "כבש", "ריבה", "ולמצוה", "הכי", "נמי", "דבעינן"]
def paragraph12 : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "(במדבר", "כח,", "ג)", "שנים", "ליום", "כנגד", "היום"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev wouldPass (required equal : Bool) := !required || equal
abbrev available (direction : Bool) := !direction

theorem textualCase (e : Bool) :
    ((words.drop 3).take 5 = ["הא", "לא", "רבי", "רחמנא", "פסולות"] ∧
     (words.drop 16).take 7 = ["והשתא", "דרבי", "רחמנא", "צפור", "תהיה", "למה", "לי"]) ∧
    (wouldPass true e ≠ wouldPass false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    ((words.drop 46).take 4 = ["שנים", "שיהיו", "שניהן", "שוין"] ∧
     (words.drop 65).take 4 = ["ההוא", "מיבעי", "ליה", "לכדתניא"] ∧
     (words.drop 72).take 4 = ["שנים", "ליום", "כנגד", "היום"]) ∧
    (available d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EqualPairsAndTheAlternativeUseOfTwo
