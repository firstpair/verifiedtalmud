import VerifiedTalmud.Catalog
/-! 23a:7. For the prohibition concerning a paternal sister, track separately the child of an enslaved woman and the child of a gentile woman. Rabbi Yosei son of Rabbi Yehuda treats the two cases separately. Read the Exodus verse as directly establishing only the first exclusion, in line with the later question to the Rabbis. With that fixed, the second still needs its own warrant. -/
namespace Talmud.OneMaternalCaseIsNotBoth
open Catalog

def words : List String := ["ורבנן", "למעוטי", "שפחה", "ועובדת", "כוכבים", "מנא", "להו", "נפקא", "להו", "(שמות", "כא,", "ד)", "מהאשה", "וילדיה", "תהיה", "לאדוניה"]

def context23ap8 : List String := ["ורבי", "יוסי", "בר'", "יהודה", "חד", "בשפחה", "וחד", "בעובדת", "כוכבים", "וצריכי", "דאי", "אשמעינן", "שפחה", "משום", "דאין", "לה", "חייס", "אבל", "עובדת", "כוכבים", "דאית", "לה", "חייס", "אימא", "לא"]
def context23ap10 : List String := ["ורבנן", "אשכחן", "שפחה", "עובדת", "כוכבים", "מנא", "להו", "וכ\"ת", "נילף", "משפחה", "הנהו", "מצרך", "צריכי"]
def answered (servant other : Bool) := servant && other
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((context23ap8.drop 0).take 4 = ["ורבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 7 = ["ורבנן", "למעוטי", "שפחה", "ועובדת", "כוכבים", "מנא", "להו"]) ∧
    (answered s g = true ↔ s = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence  :
    ((words.drop 12).take 4 = ["מהאשה", "וילדיה", "תהיה", "לאדוניה"]) ∧
    (((context23ap10.drop 1).take 6 = ["אשכחן", "שפחה", "עובדת", "כוכבים", "מנא", "להו"]) ∧ (answered true false = false ∧ answered true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneMaternalCaseIsNotBoth
