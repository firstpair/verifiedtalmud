import VerifiedTalmud.Catalog
/-! 24b:17. The psalm number follows the citation supplied in the printed text. The Talmud itself quotes only the opening words. His song addresses the ark of acacia wood and is not a biblical psalm. The model therefore stores no psalm number for him. -/
namespace Talmud.TwoSongsOfTheCows
open Catalog

def words : List String := ["ר'", "שמואל", "בר", "נחמני", "אמר", "(תהלים", "צג,", "א)", "ה'", "מלך", "גאות", "לבש", "ר'", "יצחק", "נפחא", "אמר", "רוני", "רוני", "השיטה", "התנופפי", "ברוב", "הדרך", "המחושקת", "בריקמי", "זהב", "המהוללה", "בדביר", "ארמון", "ומפוארה", "בעדי", "עדיים"]

abbrev psalmCited (p : Person) : Option Nat := if p = «rabbi-shmuel-b-nahmani» then some 93 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 13).take 2 = ["יצחק", "נפחא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 9).take 3 = ["מלך", "גאות", "לבש"]) ∧
    (psalmCited «rabbi-shmuel-b-nahmani» = some 93) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 16).take 3 = ["רוני", "רוני", "השיטה"]) ∧
    (psalmCited «rabbi-yitzhak-nappaha» = none ∧ psalmCited «rabbi-shmuel-b-nahmani» ≠ psalmCited «rabbi-yitzhak-nappaha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSongsOfTheCows
