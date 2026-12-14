import VerifiedTalmud.Catalog
/-! 136a:2–3. If viable it is a proper circumcision; if not, cutting a corpse’s flesh is no wound. The first flag says the child is viable, the second that the flesh is a corpse’s. Rav Adda bar Ahava, who says this, has two catalog entries and is left unnamed. One does not desecrate Shabbat for him: desecration requires certain viability. The first flag says he is viable, the second that this is in doubt. -/
namespace Talmud.CircumcisingEitherWay
open Catalog

def paragraph2 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "מלין", "אותו", "ממה", "נפשך", "אם", "חי", "הוא", "שפיר", "קא", "מהיל", "ואם", "לאו", "מחתך", "בבשר", "הוא"]
def paragraph3 : List String := ["ואלא", "הא", "דתניא", "ספק", "בן", "ז'", "ספק", "בן", "ח'", "אין", "מחללין", "עליו", "את", "השבת", "אמאי", "נימהליה", "ממה", "נפשך", "אם", "חי", "הוא", "שפיר", "קא", "מהיל", "ואם", "לאו", "מחתך", "בבשר", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev permittedCut (viable corpseFlesh : Bool) : Bool := viable || corpseFlesh
abbrev desecrateFor (viable doubtful : Bool) : Bool := viable && !doubtful

theorem textualCase (c : Bool) :
    ((words.drop 5).take 4 = ["מלין", "אותו", "ממה", "נפשך"]) ∧
    (permittedCut true c = true ∧ permittedCut false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v : Bool) :
    ((words.drop 23).take 11 = ["ספק", "בן", "ז'", "ספק", "בן", "ח'", "אין", "מחללין", "עליו", "את", "השבת"]) ∧
    (desecrateFor v true = false ∧ desecrateFor true false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CircumcisingEitherWay
