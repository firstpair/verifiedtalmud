import VerifiedTalmud.Catalog
/-! 13a:4. Ezra came. Fifth. -/
namespace Talmud.EzraAscendedFifthMonth
open Catalog

def words : List String := ["ותנא", "באותו", "זמן", "לשנה", "הבאה", "עלה", "עזרא", "וגלותו", "עמו", "דכתיב", "(עזרא", "ז,", "ח)", "ויבא", "ירושלים", "בחודש", "החמישי", "היא", "השנה", "השביעית", "למלך:"]

abbrev month5038 : Nat := 5

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 5).take 2 = ["עלה", "עזרא"]) else
  false

theorem textualCase  :
    (inPassage «ezra» = true ∧
     (words.drop 3).take 6 = ["לשנה", "הבאה", "עלה", "עזרא", "וגלותו", "עמו"]) ∧
    (month5038 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ezra» = true ∧
     (words.drop 15).take 2 = ["בחודש", "החמישי"]) ∧
    (month5038 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EzraAscendedFifthMonth
