import VerifiedTalmud.Catalog
/-! 20b:6–8. Rava first says that she too is forbidden by a positive command (“they shall be holy”) and a prohibition, and a positive command does not override both. The flags mark the positive command and the prohibition. When “sanctify yourselves” would make every prohibition a positive command too, Rava instead explains it as a decree: the widow from betrothal is forbidden lest one confuse her with a widow from marriage. The flags mark a widow from marriage and the decree. -/
namespace Talmud.RavaOnTheBetrothedWidow
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רבא", "אלמנה", "מן", "האירוסין", "נמי", "עשה", "ולא", "תעשה", "הוא", "דכתיב", "(ויקרא", "כא,", "ו)", "קדושים", "יהיו", "לאלהיהם"]
def paragraph7 : List String := ["ממזרת", "ונתינה", "מאי", "איכא", "למימר", "כתיב", "(ויקרא", "יא,", "מד)", "והתקדשתם"]
def paragraph8 : List String := ["אי", "הכי", "כל", "התורה", "כולה", "נמי", "עשה", "ולא", "תעשה", "הוא", "דכתיב", "והתקדשתם", "אלא", "אמר", "רבא", "גזירה", "אלמנה", "מן", "האירוסין", "אטו", "אלמנה", "מן", "הנשואין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev levirateAllowed (positive negative : Bool) : Bool := !(positive && negative)
abbrev forbiddenByDecree (fromMarriage decree : Bool) : Bool := fromMarriage || decree

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["קדושים", "יהיו", "לאלהיהם"]) ∧
    (levirateAllowed true true = false ∧ levirateAllowed false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 43).take 8 = ["גזירה", "אלמנה", "מן", "האירוסין", "אטו", "אלמנה", "מן", "הנשואין"]) ∧
    (forbiddenByDecree false true = true ∧ forbiddenByDecree false false = false ∧ forbiddenByDecree true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavaOnTheBetrothedWidow
