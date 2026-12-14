import VerifiedTalmud.Catalog
/-! 75a:18–19. The first flag marks “in fire” written first, the second “shall be burned” coming after it. For the bulls the order is reversed, so only fire itself is meant. Rabbi Yirmeya raises the bulls that are burned; Rabbi Zeira answers him. -/
namespace Talmud.InFireThenBurnedOrBurnedInFire
open Catalog

def paragraph18 : List String := ["אמר", "ליה", "רבי", "ירמיה", "לרבי", "זירא", "וכל", "היכא", "דכתיב", "באש", "תשרף", "לרבות", "כל", "שריפות", "הבאות", "מחמת", "אש", "הוא", "והא", "גבי", "פרים", "הנשרפים", "דכתיב", "בהו", "(ויקרא", "ד,", "יב)", "ושרף", "אותו", "על", "עצים", "באש", "ותניא", "באש", "ולא", "בסיד", "רותח", "ולא", "בגפסיס", "רותח"]
def paragraph19 : List String := ["א\"ל", "הכי", "השתא", "התם", "כתיב", "באש", "והדר", "תשרף", "לרבות", "כל", "שריפות", "הבאות", "מחמת", "האש", "הכא", "כתיב", "ושרף", "אותו", "על", "עצים", "באש", "לבסוף", "אש", "למימרא", "דאש", "אין", "מידי", "אחרינא", "לא"]

def words : List String := paragraph18 ++ paragraph19
abbrev includesAllBurning (fireFirst burnedAfter : Bool) := fireFirst && burnedAfter
def asker (answering : Bool) : Person := if answering then «rav-zera» else «rabbi-yirmeyah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 3 = ["לרבי", "זירא", "וכל"]) else
  false

theorem textualCase (b f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 43).take 11 = ["התם", "כתיב", "באש", "והדר", "תשרף", "לרבות", "כל", "שריפות", "הבאות", "מחמת", "האש"]) ∧
    (includesAllBurning true true = true ∧ includesAllBurning false b = false ∧ includesAllBurning f false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 40).take 3 = ["א\"ל", "הכי", "השתא"]) ∧
    (asker false = «rabbi-yirmeyah» ∧ asker true = «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InFireThenBurnedOrBurnedInFire
