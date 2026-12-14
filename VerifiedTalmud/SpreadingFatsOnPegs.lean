import VerifiedTalmud.Catalog
/-! 11a:18–19. The first flag marks the view reported in Rabbi Yehoshua’s name and the second spreading them on pegs in the wind. Rabbi Yehoshua is read as ben Ḥananya. The first flag marks a lone opinion against the many and the second an explicit ruling. Without one the halakha follows the many. -/
namespace Talmud.SpreadingFatsOnPegs
open Catalog

def paragraph18 : List String := ["תנו", "רבנן", "אין", "מולחין", "את", "החלבים", "ואין", "מהפכין", "בהן", "משום", "ר'", "יהושע", "אמרו", "שוטחן", "ברוח", "על", "גבי", "יתדות"]
def paragraph19 : List String := ["אמר", "רב", "מתנה", "הלכה", "כר'", "יהושע", "איכא", "דאמרי", "אמר", "רב", "מתנה", "אין", "הלכה", "כר'", "יהושע", "בשלמא", "למאן", "דאמר", "הלכה", "כר'", "יהושע", "אצטריך", "סד\"א", "יחיד", "ורבים", "הלכה", "כרבים", "קמ\"ל", "הלכה", "כיחיד"]

def words : List String := paragraph18 ++ paragraph19
abbrev mayHang (yehoshua onPegs : Bool) := yehoshua && onPegs
abbrev halakhaFollows (single explicitRuling : Bool) := !single || explicitRuling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 11).take 1 = ["יהושע"]) else
  if p = «rav-matenah» then decide ((words.drop 19).take 2 = ["רב", "מתנה"]) else
  false

theorem textualCase (y p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 9).take 9 = ["משום", "ר'", "יהושע", "אמרו", "שוטחן", "ברוח", "על", "גבי", "יתדות"]) ∧
    (mayHang y p = true ↔ y = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 18).take 6 = ["אמר", "רב", "מתנה", "הלכה", "כר'", "יהושע"]) ∧
    (halakhaFollows true r = r ∧ halakhaFollows false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SpreadingFatsOnPegs
