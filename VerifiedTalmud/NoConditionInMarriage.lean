import VerifiedTalmud.Catalog
/-! 107a:5–8. The flags mark a betrothed minor and one already married. Refusal after marriage would suggest that a marriage may be conditional, so only a betrothed girl refuses. The flags mark a later refusal and a consummated marriage. A man would not let his intercourse become licentious after the fact, which refusal after consummation would do. -/
namespace Talmud.NoConditionInMarriage
open Catalog

def paragraph5 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "מאי", "טעמא", "דבית", "שמאי", "לפי", "שאין", "תנאי", "בנשואין", "ואי", "נשואה", "תמאן", "אתי", "למימר", "יש", "תנאי", "בנשואין"]
def paragraph6 : List String := ["נכנסה", "לחופה", "ולא", "נבעלה", "מאי", "איכא", "למימר", "לפי", "שאין", "תנאי", "בחופה"]
def paragraph7 : List String := ["מסר", "האב", "לשלוחי", "הבעל", "מאי", "איכא", "למימר", "לא", "פלוג", "רבנן"]
def paragraph8 : List String := ["ובית", "הלל", "מידע", "ידעי", "דנישואי", "קטנה", "דרבנן", "נינהו", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "טעמא", "דבית", "שמאי", "לפי", "שאין", "אדם", "עושה", "בעילתו", "בעילת", "זנות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev bsRefusal (betrothed married : Bool) := betrothed && !married
abbrev licentious (refused consummated : Bool) := refused && consummated

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 51).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 52).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 4 = ["לפי", "שאין", "תנאי", "בנשואין"]) ∧
    (bsRefusal true false = true ∧ bsRefusal b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 60).take 6 = ["שאין", "אדם", "עושה", "בעילתו", "בעילת", "זנות"]) ∧
    (licentious true true = true ∧ licentious r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NoConditionInMarriage
