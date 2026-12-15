import VerifiedTalmud.Catalog
/-! 79a:3–5. She is a bogeret before us, so her own betrothal stands. The first flag is that Rav’s view is followed; the second that she is a bogeret now. We are concerned for both betrothals. The first flag is that Shmuel’s view is followed; it is compared with Rav’s. -/
namespace Talmud.BogeretBeforeUs
open Catalog

def paragraph3 : List String := ["גמ׳", ".וצריכא", "דאי", "אשמעינן", "גבי", "דידיה", "משום", "דגברא", "קים", "ליה", "ביוחסין", "אבל", "איתתא", "דלא", "קים", "לה", "ביוחסין", "אימא", "לא", "ניהוו", "קידושיה", "קידושין"]
def paragraph4 : List String := ["ואי", "אשמעינן", "גבי", "דידה", "משום", "דאיתתא", "דייקא", "ומינסבא", "אבל", "איהו", "אימא", "לא", "איכפת", "ליה", "צריכא"]
def paragraph5 : List String := ["איתמר", "קידשה", "אביה", "בדרך", "וקידשה", "עצמה", "בעיר", "והרי", "היא", "בוגרת", "רב", "אמר", "הרי", "היא", "בוגרת", "לפנינו", "ושמואל", "אמר", "חיישינן", "לקידושי", "שניהם"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev firstValid (rav bogeretNow : Bool) : Bool := rav && bogeretNow
abbrev needsTwoGets (shmuel : Bool) : Bool := shmuel

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 47).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 53).take 1 = ["ושמואל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 49).take 4 = ["הרי", "היא", "בוגרת", "לפנינו"]) ∧
    (firstValid true true = true ∧ firstValid true false = false ∧ firstValid false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 55).take 3 = ["חיישינן", "לקידושי", "שניהם"]) ∧
    (needsTwoGets true = true ∧ (needsTwoGets s && firstValid s true) = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BogeretBeforeUs
