import VerifiedTalmud.Catalog
/-! 56a:6–7. Fortune bed. Stood up. -/
namespace Talmud.LeatherBedOfFortune
open Catalog

def paragraph6 : List String := ["גמ׳", "מאי", "דרגש", "אמר", "עולא", "ערסא", "דגדא", "אמרו", "ליה", "רבנן", "לעולא", "הא", "דתנן", "כשהן", "מברין", "אותו", "כל", "העם", "מסובין", "על", "הארץ", "והוא", "מיסב", "על", "הדרגש", "כולה", "שתא", "לא", "יתיב", "עלה", "ההוא", "יומא", "יתיב", "עלה", "מתקיף", "לה", "רבינא", "מידי", "דהוה", "אבשר", "ויין", "דכולה", "שתא", "אי", "בעי", "אכיל", "ואי", "בעי", "לא", "אכיל", "ההוא", "יומא", "אנן", "יהבינן", "ליה"]
def paragraph7 : List String := ["אלא", "הא", "קשיא", "דתניא", "דרגש", "לא", "היה", "כופהו", "אלא", "זוקפו", "ואי", "אמרת", "ערסא", "דגדא", "הוא", "והתניא", "הכופה", "את", "מטתו", "לא", "מטתו", "בלבד", "הוא", "כופה", "אלא", "כל", "מטות", "שיש", "לו", "בתוך", "הבית", "הוא", "כופה", "הא", "לא", "קשיא"]

def words : List String := paragraph6 ++ paragraph7
abbrev bed5625 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 5).take 2 = ["ערסא", "דגדא"]) ∧
    (bed5625 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 59).take 6 = ["דרגש", "לא", "היה", "כופהו", "אלא", "זוקפו"]) ∧
    (bed5625 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeatherBedOfFortune
