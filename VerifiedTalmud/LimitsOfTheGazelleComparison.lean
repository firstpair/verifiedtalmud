import VerifiedTalmud.Catalog
/-! 15a:7–8, 15a:11–12. The separate term for a hart supports including the widely applicable priestly gifts alongside firstborn liability in the exemption. The restriction on fat survives. Classify also the disputed mother-and-young analogy by the concluding restrictions. Rav Pappa challenges Abaye using two restrictions common to ordinary and sacred livestock. Assign the blood wording to fat and the limiting term to slaughter of mother and young on one day. The two sources cover exactly the withheld comparisons. -/
namespace Talmud.LimitsOfTheGazelleComparison
open Catalog

def paragraph7 : List String := ["אי", "מה", "צבי", "ואיל", "חלבן", "מותר", "אף", "פסולי", "המוקדשין", "חלבן", "מותר", "ת\"ל", "אך", "חלק"]
def paragraph8 : List String := ["אמר", "מר", "אוציא", "את", "הבכור", "ולא", "אוציא", "את", "המתנות", "מאי", "שנא", "אוציא", "את", "הבכור", "שאין", "שוה", "בכל", "ולא", "אוציא", "את", "המתנות", "ששוות", "בכל", "ת\"ל", "איל"]
def paragraph11 : List String := ["אמר", "ליה", "אי", "הכי", "גבי", "חלבו", "נמי", "נימא", "הכי", "למאי", "מדמית", "להו", "אי", "לחולין", "חלבן", "אסור", "ואי", "לקדשים", "חלבן", "אסור"]
def paragraph12 : List String := ["אלא", "לאו", "מי", "אמרת", "אך", "ולא", "חלבן", "אימא", "נמי", "אך", "ולא", "אותו", "ואת", "בנו"]
def context15ap9 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "אי", "מה", "צבי", "ואיל", "אין", "אותו", "ואת", "בנו", "נוהג", "בהן", "אף", "פסולי", "המוקדשין", "אין", "אותו", "ואת", "בנו", "נוהג", "בו"]
def context15ap13 : List String := ["רבא", "אמר", "אך", "לאותו", "ואת", "בנו", "הוא", "דאתא", "וחלבו", "מדמו", "נפקא", "דכתיב", "(דברים", "טו,", "כג)", "רק", "את", "דמו", "לא", "תאכל"]
def context15ap6 : List String := ["אוציא", "אני", "את", "הבכורה", "ולא", "אוציא", "את", "המתנות", "תלמוד", "לומר", "איל", "מה", "איל", "פטור", "מן", "הבכורה", "ומן", "המתנות", "אף", "פסולי", "המוקדשין", "פטורין", "מן", "הבכורה", "ומן", "המתנות"]
def context15ap14 : List String := ["מאי", "דמו", "אילימא", "דמו", "ממש", "לא", "יהא", "אלא", "דמן", "דצבי", "ואיל", "אטו", "דמן", "דצבי", "ואיל", "מי", "שרי", "אלא", "דמו", "חלבו"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph11 ++ paragraph12

inductive Rule where
  | firstborn | gifts | fat | pairSlaughter
  deriving DecidableEq
def compared : Rule → Bool
  | .firstborn | .gifts => true
  | _ => false
def exceptionGiven (separateBlood : Bool) : Rule → Bool
  | .fat => separateBlood
  | .pairSlaughter => !separateBlood
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context15ap9.drop 0).take 4 = ["אמר", "ליה", "רב", "פפא"]) else
  if p = «abaye» then decide ((context15ap9.drop 4).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((context15ap13.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem extent (x : Rule) :
    ((context15ap6.drop 18).take 8 = ["אף", "פסולי", "המוקדשין", "פטורין", "מן", "הבכורה", "ומן", "המתנות"] ∧
     (words.drop 6).take 8 = ["אף", "פסולי", "המוקדשין", "חלבן", "מותר", "ת\"ל", "אך", "חלק"] ∧
     (words.drop 31).take 8 = ["ולא", "אוציא", "את", "המתנות", "ששוות", "בכל", "ת\"ל", "איל"]) ∧
    (compared x = false ↔ x = .fat ∨ x = .pairSlaughter) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem allocation (x : Rule) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context15ap14.drop 17).take 3 = ["אלא", "דמו", "חלבו"] ∧
     (words.drop 51).take 8 = ["אי", "לחולין", "חלבן", "אסור", "ואי", "לקדשים", "חלבן", "אסור"] ∧
     (words.drop 66).take 7 = ["אימא", "נמי", "אך", "ולא", "אותו", "ואת", "בנו"]) ∧
    ((exceptionGiven true x || exceptionGiven false x) = !compared x ∧ (exceptionGiven true x && exceptionGiven false x) = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LimitsOfTheGazelleComparison
