import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:13–14. The first flag marks the juxtaposition of the two passages and the second the atonement of offerings. The inference needs both. Count one each for the tunic, the trousers, the mitre and the belt. Rabbi Ḥanina, quoted for the mitre, is not linked because the name has several bearers. -/
namespace Talmud.VestmentsAtoneLikeOfferings
open Catalog

def paragraph13 : List String := ["איני", "והא", "אמר", "ר'", "ענני", "בר", "ששון", "למה", "נסמכה", "פרשת", "בגדי", "כהונה", "לפרשת", "קרבנות", "לומר", "לך", "מה", "קרבנות", "מכפרין", "אף", "בגדי", "כהונה", "מכפרין", "כתונת", "מכפרת", "על", "שפיכות", "דמים", "דכתיב", "(בראשית", "לז,", "לא)", "ויטבלו", "את", "הכתנת", "בדם", "מכנסים", "מכפרים", "על", "גילוי", "עריות", "דכתיב", "(שמות", "כח,", "מב)", "ועשה", "להם", "מכנסי", "בד", "לכסות", "בשר", "ערוה"]
def paragraph14 : List String := ["מצנפת", "מכפרת", "על", "גסי", "הרוח", "כדרבי", "חנינא", "דא\"ר", "חנינא", "יבא", "דבר", "שבגובה", "ויכפר", "על", "מעשה", "גובה", "אבנט", "מכפרת", "על", "הרהור", "הלב", "אהיכא", "דאיתיה", "(דכתיב", "(שמות", "כח,", "לה)", "והיה", "על", "לב", "אהרן)"]

def words : List String := paragraph13 ++ paragraph14
abbrev vestmentsAtone (juxtaposed offeringsAtone : Bool) := juxtaposed && offeringsAtone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-anani-b-sason» then decide ((words.drop 4).take 3 = ["ענני", "בר", "ששון"]) else
  false

theorem textualCase (j o : Bool) :
    (inPassage «rabbi-anani-b-sason» = true ∧
     (words.drop 16).take 7 = ["מה", "קרבנות", "מכפרין", "אף", "בגדי", "כהונה", "מכפרין"]) ∧
    (vestmentsAtone j o = true ↔ j = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases o <;> decide

theorem consequence (t r m b : Nat) :
    (inPassage «rabbi-anani-b-sason» = true ∧
     (words.drop 52).take 5 = ["מצנפת", "מכפרת", "על", "גסי", "הרוח"]) ∧
    (t = 1 → r = 1 → m = 1 → b = 1 → t + r + m + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.VestmentsAtoneLikeOfferings
