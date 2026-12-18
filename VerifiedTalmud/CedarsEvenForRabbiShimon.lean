import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30a:12–13. The first flag marks one who holds the prohibition of set-aside items in general, as Rabbi Yehuda does; the second marks costly wood such as cedar and fir. With the first flag true the wood is set aside whatever its value. -/
namespace Talmud.CedarsEvenForRabbiShimon
open Catalog

def paragraph12 : List String := ["אימא", "סיפא", "אבל", "לא", "בעצים", "שבמוקצה", "אתאן", "לר'", "יהודה", "דאית", "ליה", "מוקצה", "הכא", "בארזי", "ואשוחי", "עסקינן", "דמוקצה", "מחמת", "חסרון", "כיס", "ואפילו", "רבי", "שמעון", "מודה"]
def paragraph13 : List String := ["איכא", "דמתני", "לה", "אסיפא", "אבל", "לא", "בעצים", "שבמוקצה", "אמר", "רב", "כהנא", "זאת", "אומרת", "אין", "מתחילין", "באוצר", "תחלה", "מני", "רבי", "יהודה", "היא", "דאית", "ליה", "מוקצה", "אימא", "רישא", "מתחילין", "בערמת", "התבן", "אתאן", "לר\"ש", "דלית", "ליה", "מוקצה", "התם", "בתבנא", "סריא"]

def words : List String := paragraph12 ++ paragraph13
abbrev setAside (holdsMuktze costly : Bool) := holdsMuktze || costly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 4 = ["יהודה", "דאית", "ליה", "מוקצה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 21).take 3 = ["רבי", "שמעון", "מודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph13.drop 9).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (h c : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 8 = ["דמוקצה", "מחמת", "חסרון", "כיס", "ואפילו", "רבי", "שמעון", "מודה"]) ∧
    (setAside h c = false ↔ h = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

theorem consequence (c : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 4 = ["אין", "מתחילין", "באוצר", "תחלה"]) ∧
    (setAside true c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CedarsEvenForRabbiShimon
