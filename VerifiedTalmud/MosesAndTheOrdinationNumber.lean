import VerifiedTalmud.Catalog
/-! 13b:10. Abaye challenges Rav Yosef to derive the required three. Counting Moses as one person or as the court of seventy-one gives no reading with the proposed number. Reading Moses as the court puts the count above three. The literal count puts it below. The objection ends unresolved. -/
namespace Talmud.MosesAndTheOrdinationNumber
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "יוסף", "מיסמך", "סבי", "בשלשה", "מנלן", "אילימא", "מדכתיב", "(במדבר", "כז,", "כג)", "ויסמוך", "את", "ידיו", "עליו", "אי", "הכי", "תסגי", "בחד", "וכי", "תימא", "משה", "במקום", "שבעים", "וחד", "קאי", "אי", "הכי", "ליבעי", "שבעים", "וחד", "קשיא"]

def modelCount (representsCourt : Bool) : Nat := if representsCourt then 71 else 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  if p = «moses» then decide ((words.drop 23).take 1 = ["משה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «moses» = true ∧
     (words.drop 4).take 4 = ["מיסמך", "סבי", "בשלשה", "מנלן"] ∧
     (words.drop 17).take 4 = ["אי", "הכי", "תסגי", "בחד"] ∧
     (words.drop 23).take 5 = ["משה", "במקום", "שבעים", "וחד", "קאי"]) ∧
    (modelCount c ≠ 3) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 4 = ["אי", "הכי", "תסגי", "בחד"] ∧
     (words.drop 28).take 6 = ["אי", "הכי", "ליבעי", "שבעים", "וחד", "קשיא"]) ∧
    ((3 < modelCount c ↔ c = true) ∧ (modelCount c < 3 ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MosesAndTheOrdinationNumber
