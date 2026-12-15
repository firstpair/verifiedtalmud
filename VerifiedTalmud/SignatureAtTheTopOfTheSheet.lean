import VerifiedTalmud.Catalog
/-! 167a:2–3. The first flag marks a signature at the top of the sheet, the second blank space left above it. At the end of a sheet someone could write a debt above it. He signed at the top of the sheet, which is safe whatever space remains. -/
namespace Talmud.SignatureAtTheTopOfTheSheet
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "האי", "מאן", "דבעי", "למחוי", "חתימות", "ידיה", "בבי", "דינא", "לא", "לחוי", "בסוף", "מגילתא", "דלמא", "משכח", "לה", "אחר", "וכתיב", "דמסיק", "ביה", "זוזי", "ותנן", "הוציא", "עליו", "כתב", "ידו", "שהוא", "חייב", "לו", "גובה", "מנכסים", "בני", "חורין"]
def paragraph3 : List String := ["ההוא", "בזבינא", "דאתא", "לקמיה", "דאביי", "אמר", "ליה", "ניחזי", "לי", "מר", "חתימות", "ידיה", "דכי", "אתו", "רבנן", "מחוו", "לי", "מעברנא", "להו", "בלא", "מכסא", "אחוי", "ליה", "בריש", "מגילתא", "הוה", "קא", "נגיד", "ביה", "א\"ל", "כבר", "קדמוך", "רבנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev safeSignature (atTop blankBelow : Bool) : Bool := atTop || !blankBelow

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 37).take 2 = ["לקמיה", "דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 4 = ["לא", "לחוי", "בסוף", "מגילתא"]) ∧
    (safeSignature false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 55).take 4 = ["אחוי", "ליה", "בריש", "מגילתא"]) ∧
    (safeSignature true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SignatureAtTheTopOfTheSheet
