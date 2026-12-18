import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 61a:8–9. Write 0 for the right foot and 1 for the left. The list gives putting on right, putting on left, tying left, tying right. Each shoe is put on once and tied once. -/
namespace Talmud.BothShoesObserved
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "אביי", "דילמא", "רבי", "יוחנן", "הא", "מתני'", "לא", "הוה", "שמיע", "ליה", "ואי", "הוה", "שמיע", "ליה", "הוה", "הדר", "ביה", "ואי", "נמי", "שמיע", "ליה", "וקסבר", "אין", "הלכה", "כאותה", "משנה"]
def paragraph9 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "ירא", "שמים", "יוצא", "ידי", "שתיהן", "ומנו", "מר", "בריה", "דרבנא", "היכי", "עביד", "סיים", "דימיניה", "ולא", "קטר", "וסיים", "דשמאליה", "וקטר", "והדר", "קטר", "דימיניה", "אמר", "רב", "אשי", "חזינא", "לרב", "כהנא", "דלא", "קפיד"]

def words : List String := paragraph8 ++ paragraph9
abbrev order : List Nat := [0, 1, 1, 0]

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rabbana» then decide ((words.drop 39).take 3 = ["מר", "בריה", "דרבנא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 30).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav-ashi» then decide ((words.drop 56).take 1 = ["אשי"]) else
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph9.drop 30).take 2 = ["לרב", "כהנא"]) else
  false

theorem textualCase  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «mar-b-rabbana» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 10 = ["סיים", "דימיניה", "ולא", "קטר", "וסיים", "דשמאליה", "וקטר", "והדר", "קטר", "דימיניה"]) ∧
    (order.length = 4 ∧ order.head? = some 0 ∧ order.getLast? = some 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «mar-b-rabbana» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 5 = ["ירא", "שמים", "יוצא", "ידי", "שתיהן"]) ∧
    (order.count 0 = 2 ∧ order.count 1 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothShoesObserved
