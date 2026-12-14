import VerifiedTalmud.Catalog
/-! 47b:12–14. The flags record a written deed of transfer and delivery of the note; the third flag, false here, marks Rabbi’s view. The first flag records the clause transferring the note and all its liens. -/
namespace Talmud.DocumentsAcquiredByDelivery
open Catalog

def paragraph12 : List String := ["במלוה", "בשטר", "במאי", "פליגי", "בפלוגתא", "דרבי", "ורבנן", "קמיפלגי", "דתניא", "אותיות", "נקנות", "במסירה", "דברי", "רבי", "וחכ\"א", "בין", "שכתב", "ולא", "מסר", "בין", "שמסר", "ולא", "כתב", "לא", "קנה", "עד", "שיכתוב", "וימסור"]
def paragraph13 : List String := ["מר", "אית", "ליה", "דרבי", "ומר", "לית", "ליה", "דרבי"]
def paragraph14 : List String := ["ואיבעית", "אימא", "דכ\"ע", "לית", "להו", "דרבי", "והכא", "בדרב", "פפא", "קמיפלגי", "דאמר", "רב", "פפא", "האי", "מאן", "דזבין", "שטרא", "לחבריה", "צריך", "למיכתב", "ליה", "קני", "לך", "הוא", "וכל", "שעבודיה", "מר", "אית", "ליה", "דרב", "פפא", "ומר", "לית", "ליה", "דרב", "פפא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev acquired (written delivered followsRabbi : Bool) := delivered && (written || followsRabbi)
abbrev fullSale (lienClause followsPappa : Bool) := lienClause || !followsPappa

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 4 = ["נקנות", "במסירה", "דברי", "רבי"]) else
  if p = «rav-pappa» then decide ((words.drop 46).take 4 = ["דאמר", "רב", "פפא", "האי"]) else
  false

theorem textualCase (w d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 25).take 3 = ["עד", "שיכתוב", "וימסור"]) ∧
    (acquired w d false = true ↔ w = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 57).take 5 = ["קני", "לך", "הוא", "וכל", "שעבודיה"]) ∧
    (fullSale c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DocumentsAcquiredByDelivery
