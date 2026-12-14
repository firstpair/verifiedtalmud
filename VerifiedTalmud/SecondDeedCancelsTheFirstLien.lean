import VerifiedTalmud.Catalog
/-! 44a:1–2. The first flag says the second marriage contract states “I added a hundred to the two hundred”, the second that a second document was written. Without the clause, writing a second contract waives the first lien; with it the first lien survives. The second deed cancels the first, unless something in it shows otherwise; this is the case without the added clause. -/
namespace Talmud.SecondDeedCancelsTheFirstLien
open Catalog

def paragraph1 : List String := ["הכא", "נמי", "היינו", "טעמא", "דלא", "גביא", "מדלא", "כתב", "לה", "אוסיפית", "לך", "מאה", "אמאתים", "אחולי", "אחילתיה", "לשעבודא", "קמא"]
def paragraph2 : List String := ["אמר", "מר", "אי", "בעיא", "בהאי", "גביא", "אי", "בעיא", "בהאי", "גביא", "לימא", "פליגא", "דרב", "נחמן", "דאמר", "רב", "נחמן", "שני", "שטרות", "היוצאין", "בזה", "אחר", "זה", "ביטל", "שני", "את", "הראשון"]

def words : List String := paragraph1 ++ paragraph2
abbrev firstLienSurvives (wroteAddition secondDocument : Bool) : Bool := wroteAddition || !secondDocument

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 31).take 3 = ["דאמר", "רב", "נחמן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 4 = ["אחולי", "אחילתיה", "לשעבודא", "קמא"]) ∧
    (firstLienSurvives true true = true ∧ firstLienSurvives w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 10 = ["שני", "שטרות", "היוצאין", "בזה", "אחר", "זה", "ביטל", "שני", "את", "הראשון"]) ∧
    (firstLienSurvives false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SecondDeedCancelsTheFirstLien
