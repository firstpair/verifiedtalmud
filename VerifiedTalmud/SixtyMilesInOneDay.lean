import VerifiedTalmud.Catalog
/-! 36a:1–2. Rabbi Shimon. Over sixty miles. -/
namespace Talmud.SixtyMilesInOneDay
open Catalog

def paragraph1 : List String := ["כמאן", "כר'", "שמעון"]
def paragraph2 : List String := ["בא", "וראה", "כמה", "נסים", "נעשו", "באותו", "היום", "עברו", "ישראל", "את", "הירדן", "ובאו", "להר", "גריזים", "ולהר", "עיבל", "יתר", "מששים", "מיל", "ואין", "כל", "בריה", "יכולה", "לעמוד", "בפניהם", "וכל", "העומד", "בפניהם", "מיד", "נתרז", "שנאמר", "(שמות", "כג,", "כז)", "את", "אימתי", "אשלח", "לפניך", "והמותי", "את", "כל", "העם", "אשר", "תבא", "בהם", "וגו'"]

def words : List String := paragraph1 ++ paragraph2
abbrev miles3878 : Nat := 60

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["כר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["כמאן", "כר'", "שמעון"]) ∧
    (miles3878 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 8 = ["ובאו", "להר", "גריזים", "ולהר", "עיבל", "יתר", "מששים", "מיל"]) ∧
    (miles3878 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixtyMilesInOneDay
