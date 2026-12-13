import VerifiedTalmud.Catalog
/-! 16a:9. Given the two tasks and the alternatives in the story, removing access to both services means Haman must personally supply both for the preparations to be complete. Even granting the former barber’s ability to cut hair, with both services closed the outstanding condition is that he also take on the bath attendant’s role. -/
namespace Talmud.EstherClosesTheBathhouses
open Catalog

def words : List String := ["שדרה", "אסתר", "ואסרתינהו", "לכולהו", "בי", "בני", "ולכולהו", "אומני", "עייליה", "איהו", "לבי", "בני", "ואסחיה", "ואזיל", "ואייתי", "זוזא", "מביתיה", "וקא", "שקיל", "ביה", "מזייה", "בהדי", "דקא", "שקיל", "ליה", "אינגד", "ואיתנח", "אמר", "ליה", "אמאי", "קא", "מיתנחת", "אמר", "ליה", "גברא", "דהוה", "חשיב", "ליה", "למלכא", "מכולהו", "רברבנוהי", "השתא", "לישוייה", "בלאני", "וספר", "אמר", "ליה", "רשע", "ולאו", "ספר", "של", "כפר", "קרצום", "היית", "תנא", "המן", "ספר", "של", "כפר", "קרצום", "היה", "עשרים", "ושתים", "שנה"]

def ready (bath barber ownBath ownCut : Bool) := (bath || ownBath) && (barber || ownCut)

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 1).take 1 = ["אסתר"]) else
  if p = «haman» then decide ((words.drop 55).take 1 = ["המן"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 0).take 8 = ["שדרה", "אסתר", "ואסרתינהו", "לכולהו", "בי", "בני", "ולכולהו", "אומני"] ∧
     (words.drop 8).take 5 = ["עייליה", "איהו", "לבי", "בני", "ואסחיה"]) ∧
    (ready false false x y = true ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 41).take 4 = ["השתא", "לישוייה", "בלאני", "וספר"] ∧
     (words.drop 54).take 10 = ["תנא", "המן", "ספר", "של", "כפר", "קרצום", "היה", "עשרים", "ושתים", "שנה"]) ∧
    (ready false false b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.EstherClosesTheBathhouses
