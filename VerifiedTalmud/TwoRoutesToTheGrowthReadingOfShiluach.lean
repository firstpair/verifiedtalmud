import VerifiedTalmud.Catalog
/-! 3a:7–10. The verbal analogy to Ezekiel supplies one route to growth. Job is a book citation. Hold the original vow fixed. Growth of watered produce supplies a second route. Compare the support available with and without that interpretation. -/
namespace Talmud.TwoRoutesToTheGrowthReadingOfShiluach
open Catalog

def paragraph7 : List String := ["הרי", "עלי", "לשלח", "פרע", "הרי", "זה", "נזיר:", "ממאי", "דהדין", "שילוח", "ריבויא", "הוא", "דכתיב", "(שיר", "השירים", "ד,", "יג)", "שלחיך", "פרדס", "רמונים"]
def paragraph8 : List String := ["אימא", "מידי", "דעבורי", "כדכתיב", "(איוב", "ה,", "י)", "ושולח", "מים", "על", "פני", "חוצות"]
def paragraph9 : List String := ["תנא", "פרע", "פרע", "יליף", "כתיב", "הכא", "(במדבר", "ו,", "ה)", "קדוש", "יהיה", "גדל", "פרע", "וכתיב", "התם", "גבי", "כהן", "הדיוט", "(יחזקאל", "מד,", "כ)", "ופרע", "לא", "ישלחו"]
def paragraph10 : List String := ["ואיבעית", "אימא", "האי", "שולח", "מים", "נמי", "ריבוי", "הוא", "(כדמתרגם", "רב", "יוסף)", "דכד", "משקין", "ליה", "מיא", "לפירא", "ורבי:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev witnesses := [«book-of-job»,«ezekiel»,«rav-yosef-b-chiyya»]
abbrev supported (locks irrigation : Bool) := locks || irrigation

def inPassage (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 24).take 1 = ["(איוב"]) else
  if p = «ezekiel» then decide ((words.drop 50).take 1 = ["(יחזקאל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 65).take 2 = ["רב", "יוסף)"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «book-of-job» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 7 = ["הרי", "עלי", "לשלח", "פרע", "הרי", "זה", "נזיר:"] ∧
     (words.drop 20).take 3 = ["אימא", "מידי", "דעבורי"] ∧
     (words.drop 32).take 4 = ["תנא", "פרע", "פרע", "יליף"]) ∧
    (witnesses.Nodup ∧ supported true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «book-of-job» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 56).take 8 = ["ואיבעית", "אימא", "האי", "שולח", "מים", "נמי", "ריבוי", "הוא"] ∧
     (words.drop 64).take 3 = ["(כדמתרגם", "רב", "יוסף)"]) ∧
    (supported l true ≠ supported l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoRoutesToTheGrowthReadingOfShiluach
