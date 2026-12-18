import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64b:12–13. For wine, record permission to drink. Keep the two versions separate and leave the speaker under the short name given here. For courtyard rights true marks applicability of the comparison with a gentile. Rav Naḥman bar Yitzḥak limits the inference to those rights, leaving revocation undecided here. -/
namespace Talmud.TwoReportsAboutTheResidentsWine
open Catalog

def paragraph12 : List String := ["ולשאר", "כל", "דבר", "הרי", "הוא", "כעובד", "כוכבים", "רבן", "שמעון", "אומר", "יינו", "יין", "נסך", "ואמרי", "לה", "מותר", "בשתיה"]
def paragraph13 : List String := ["קתני", "מיהא", "ולשאר", "כל", "דבריו", "הרי", "הוא", "כעובד", "כוכבים", "למאי", "הלכתא", "לאו", "דמבטל", "עבודת", "כוכבים", "כעובד", "כוכבים", "אר\"נ", "בר", "יצחק", "לא", "ליתן", "רשות", "ולבטל", "רשות"]

def words : List String := paragraph12 ++ paragraph13
inductive Domain1298 where
  | wine | worship | courtyard
  deriving DecidableEq
open Domain1298
abbrev inferred1298 (lenient : Bool) (d : Domain1298) : Option Bool := match d with
  | wine => some lenient
  | courtyard => some true
  | worship => none

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-avodah-zarah-64b» then decide ((words.drop 7).take 2 = ["רבן", "שמעון"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 34).take 3 = ["אר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-avodah-zarah-64b» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 7 = ["יינו", "יין", "נסך", "ואמרי", "לה", "מותר", "בשתיה"]) ∧
    (inferred1298 false wine = some false ∧ inferred1298 true wine = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabban-shimon-avodah-zarah-64b» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 6 = ["לאו", "דמבטל", "עבודת", "כוכבים", "כעובד", "כוכבים"] ∧
     (words.drop 37).take 5 = ["לא", "ליתן", "רשות", "ולבטל", "רשות"]) ∧
    (inferred1298 l courtyard = some true ∧ inferred1298 l worship = none) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoReportsAboutTheResidentsWine
