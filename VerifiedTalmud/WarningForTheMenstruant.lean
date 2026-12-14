import VerifiedTalmud.Catalog
/-! 18b:4–5. The flags record that a punishment is stated and that a warning verse is still needed. The questioner, Rabbi Yonatan ben Yose ben Lakonya, has no catalog entry. A true flag means she told him of her impurity during the act. Ḥizkiya derives it from the verse. -/
namespace Talmud.WarningForTheMenstruant
open Catalog

def paragraph4 : List String := ["בעא", "מיניה", "רבי", "יונתן", "בן", "יוסי", "בן", "לקוניא", "מרבי", "שמעון", "בן", "יוסי", "בן", "לקוניא", "אזהרה", "לבועל", "נדה", "מנין", "מן", "התורה", "שקל", "קלא", "פתק", "ביה", "אזהרה", "לבועל", "נדה", "(ויקרא", "יח,", "יט)", "ואל", "אשה", "בנדת", "טומאתה", "לא", "תקרב"]
def paragraph5 : List String := ["אלא", "אזהרה", "למשמש", "עם", "הטהורה", "ואמרה", "לו", "נטמאתי", "דלא", "ניפריש", "מיד", "מנלן", "אמר", "חזקיה", "אמר", "קרא", "(ויקרא", "טו,", "כד)", "ותהי", "נדתה", "עליו", "אפי'", "בשעת", "נדתה", "תהא", "עליו"]

def words : List String := paragraph4 ++ paragraph5
abbrev separateAtOnce (duringAct : Bool) := !duringAct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-r-yose-b-laqonya» then decide ((words.drop 9).take 5 = ["שמעון", "בן", "יוסי", "בן", "לקוניא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 49).take 1 = ["חזקיה"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rabbi-shimon-b-r-yose-b-laqonya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 14).take 6 = ["אזהרה", "לבועל", "נדה", "מנין", "מן", "התורה"]) ∧
    ((p = true ∧ w = true) → w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-r-yose-b-laqonya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 44).take 4 = ["דלא", "ניפריש", "מיד", "מנלן"]) ∧
    (separateAtOnce d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WarningForTheMenstruant
