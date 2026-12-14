import VerifiedTalmud.Catalog
/-! 44a:5–8. The flag marks a lamp that has gone out. The father permits only then and the son even while it burns. The flag marks a small lamp that the owner expects to go out. Ulla had assigned the clause to Rabbi Yehuda instead. -/
namespace Talmud.LampOilFatherAndSon
open Catalog

def paragraph5 : List String := ["אמר", "אביי", "רבי", "אליעזר", "ברבי", "שמעון", "סבר", "לה", "כאבוה", "בחדא", "ופליג", "עליה", "בחדא", "סבר", "לה", "כאבוה", "בחדא", "דלית", "ליה", "מוקצה", "ופליג", "עליה", "בחדא", "דאילו", "אבוה", "סבר", "כבה", "אין", "לא", "כבה", "לא", "ואיהו", "סבר", "אע\"ג", "דלא", "כבה"]
def paragraph6 : List String := ["אבל", "כוס", "וקערה", "ועששית", "לא", "יזיזם", "ממקומם", "מאי", "שנא", "הני", "אמר", "עולא", "סיפא", "אתאן", "לר'", "יהודה"]
def paragraph7 : List String := ["מתקיף", "לה", "מר", "זוטרא", "אי", "הכי", "מאי", "אבל", "אלא", "אמר", "מר", "זוטרא", "לעולם", "רבי", "שמעון", "וכי", "קשרי", "רבי", "שמעון", "בנר", "זוטא", "דדעתיה", "עלויה", "אבל", "הני", "דנפישי", "לא"]
def paragraph8 : List String := ["והתניא", "מותר", "השמן", "שבנר", "ושבקערה", "אסור", "ורבי", "שמעון", "מתיר", "התם", "קערה", "דומיא", "דנר", "הכא", "קערה", "דומיא", "דכוס"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev fatherPermits (out : Bool) := out
abbrev sonPermits (_out : Bool) := true
abbrev shimonPermits (small : Bool) := small

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 3).take 3 = ["אליעזר", "ברבי", "שמעון"]) else
  if p = «ulla» then decide ((words.drop 47).take 1 = ["עולא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 51).take 1 = ["יהודה"]) else
  if p = «mar-zutra» then decide ((words.drop 55).take 1 = ["זוטרא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 64).take 3 = ["לעולם", "רבי", "שמעון"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 7 = ["סבר", "לה", "כאבוה", "בחדא", "ופליג", "עליה", "בחדא"] ∧
     (words.drop 25).take 6 = ["סבר", "כבה", "אין", "לא", "כבה", "לא"]) ∧
    (fatherPermits o ≠ sonPermits o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 71).take 8 = ["בנר", "זוטא", "דדעתיה", "עלויה", "אבל", "הני", "דנפישי", "לא"] ∧
     (words.drop 89).take 3 = ["קערה", "דומיא", "דנר"] ∧
     (words.drop 93).take 3 = ["קערה", "דומיא", "דכוס"]) ∧
    (shimonPermits s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LampOilFatherAndSon
