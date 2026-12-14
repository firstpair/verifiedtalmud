import VerifiedTalmud.Catalog
/-! 34a:10. The first flag marks nightfall, the second pots still boiling. By night they cool, and he might reheat them. At twilight pots are generally still boiling, so there is no concern. -/
namespace Talmud.InsulatingAfterNightfall
open Catalog

def words : List String := ["(ואמר)", "רבא", "מפני", "מה", "אמרו", "אין", "טומנין", "בדבר", "שאינו", "מוסיף", "הבל", "משחשכה", "גזרה", "שמא", "ירתיח", "אמר", "ליה", "אביי", "אי", "הכי", "בין", "השמשות", "נמי", "ניגזר", "א\"ל", "סתם", "קדירות", "רותחות", "הן"]

abbrev insulationBanned (afterDark potsBoiling : Bool) : Bool := afterDark && !potsBoiling

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 3 = ["גזרה", "שמא", "ירתיח"]) ∧
    (insulationBanned true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 4 = ["סתם", "קדירות", "רותחות", "הן"]) ∧
    (insulationBanned d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.InsulatingAfterNightfall
