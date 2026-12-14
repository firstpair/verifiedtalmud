import VerifiedTalmud.Catalog
/-! 49b:10–11. Read the Aramaic numeral as twenty and four. Count Rabbi Yehuda with his jug and Rabbi Shimon with his basket. -/
namespace Talmud.LaborHonorsWorker
open Catalog

def paragraph10 : List String := ["אמר", "לי'", "ההוא", "צדוקי", "לרבי", "יהודה", "פניך", "דומין", "אי", "כמלוי", "רבית", "אי", "כמגדלי", "חזירין", "א\"ל", "ביהודאי", "תרוייהו", "אסירן", "אלא", "עשרים", "וארבעה", "בית", "הכסא", "אית", "לי", "מן", "ביתא", "עד", "בי", "מדרשא", "וכל", "שעה", "ושעה", "אני", "נכנס", "לכל", "אחד", "ואחד"]
def paragraph11 : List String := ["ר'", "יהודה", "כד", "אזיל", "לבי", "מדרשא", "שקיל", "גולפא", "על", "כתפיה", "אמר", "גדולה", "מלאכה", "שמכבדת", "את", "בעליה", "רבי", "שמעון", "שקיל", "צנא", "על", "כתפיה", "אמר", "גדולה", "מלאכה", "שמכבדת", "את", "בעליה"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["לרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 54).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 4 = ["עשרים", "וארבעה", "בית", "הכסא"]) ∧
    (a = 20 → b = 4 → a + b = 24) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 5 = ["גדולה", "מלאכה", "שמכבדת", "את", "בעליה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LaborHonorsWorker
