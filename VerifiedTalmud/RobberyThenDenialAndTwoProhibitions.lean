import VerifiedTalmud.Catalog
/-! 111a:14–16. The first flag says the employer first took the wages by refusing to pay, the second that he later denied owing them. Robbery is both together; the verse “or of robbery” implies an earlier admission. The first flag selects Rava’s view, the second says the employer withheld the wages. For Rava the two are the same act, named twice so that withholding violates two prohibitions. -/
namespace Talmud.RobberyThenDenialAndTwoProhibitions
open Catalog

def paragraph14 : List String := ["ולרב", "ששת", "מאי", "שנא", "עושק", "דקשיא", "ליה", "ומאי", "שנא", "גזל", "דלא", "קשיא", "ליה", "אמר", "לך", "גזל", "דגזליה", "והדר", "כפריה"]
def paragraph15 : List String := ["אי", "הכי", "אפילו", "עושק", "נמי", "דהדר", "כפריה", "הכי", "השתא", "בשלמא", "התם", "כתיב", "(ויקרא", "ה,", "כא)", "או", "בגזל", "מכלל", "דאודי", "ליה", "מעיקרא", "אבל", "גבי", "עושק", "מי", "כתיב", "או", "בעושק", "(ויקרא", "ה,", "כא)", "או", "עשק", "כתיב", "שעשקו", "כבר"]
def paragraph16 : List String := ["רבא", "אמר", "זה", "הוא", "עושק", "זהו", "גזל", "ולמה", "חלקן", "הכתוב", "לעבור", "עליו", "בשני", "לאוין:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev robberyBySheshet (tookFirst deniedLater : Bool) := tookFirst && deniedLater
abbrev prohibitionsViolated (ravaView withheld : Bool) : Bool := ravaView && withheld

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 4 = ["ולרב", "ששת", "מאי", "שנא"]) else
  if p = «rava» then decide ((words.drop 55).take 5 = ["רבא", "אמר", "זה", "הוא", "עושק"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["גזל", "דגזליה", "והדר", "כפריה"]) ∧
    (robberyBySheshet t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence (r w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 62).take 6 = ["ולמה", "חלקן", "הכתוב", "לעבור", "עליו", "בשני"]) ∧
    (prohibitionsViolated r w = true ↔ r = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.RobberyThenDenialAndTwoProhibitions
