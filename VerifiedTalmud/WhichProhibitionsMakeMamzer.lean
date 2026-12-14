import VerifiedTalmud.Catalog
/-! 49a:4–7. The first flag marks a union forbidden only by a positive commandment. It is included on Rabbi Yeshevav’s view alone. -/
namespace Talmud.WhichProhibitionsMakeMamzer
open Catalog

def paragraph4 : List String := ["גמ׳", "מ\"ט", "דרבי", "עקיבא", "דכתיב", "(דברים", "כג,", "א)", "לא", "יקח", "איש", "את", "אשת", "אביו", "ולא", "יגלה", "כנף", "אביו", "כנף", "שראה", "אביו", "לא", "יגלה"]
def paragraph5 : List String := ["וסבר", "לה", "כר'", "יהודה", "דאמר", "באנוסת", "אביו", "הכתוב", "מדבר", "דהויא", "לה", "חייבי", "לאוין"]
def paragraph6 : List String := ["וסמיך", "ליה", "(דברים", "כג,", "ג)", "לא", "יבא", "ממזר", "בקהל", "ה'", "אלמא", "מהני", "הוי", "ממזר"]
def paragraph7 : List String := ["ולרבי", "סימאי", "דמרבה", "שאר", "חייבי", "לאוין", "דלאו", "דשאר", "ולרבי", "ישבב", "דמרבה", "אפילו", "חייבי", "עשה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev included (positiveOnly followsYeshevav : Bool) := followsYeshevav || !positiveOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["דרבי", "עקיבא"]) else
  if p = «rebbi-simai» then decide ((words.drop 50).take 2 = ["ולרבי", "סימאי"]) else
  if p = «rabbi-yeshevav» then decide ((words.drop 58).take 2 = ["ולרבי", "ישבב"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-yeshevav» = true ∧
     (words.drop 32).take 4 = ["דהויא", "לה", "חייבי", "לאוין"]) ∧
    (included false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «rabbi-yeshevav» = true ∧
     (words.drop 58).take 6 = ["ולרבי", "ישבב", "דמרבה", "אפילו", "חייבי", "עשה"]) ∧
    (included true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WhichProhibitionsMakeMamzer
