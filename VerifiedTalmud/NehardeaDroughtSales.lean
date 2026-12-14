import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97a:12–14. A true flag marks a sale made in error. The Gemara explains that the wheat ship was already waiting in the bends of the river. Rami bar Shmuel presses the consequence for future buyers. The model records only the criterion of error. -/
namespace Talmud.NehardeaDroughtSales
open Catalog

def paragraph12 : List String := ["ת\"ש", "דההוא", "בצורתא", "דהוה", "בנהרדעא", "זבנינהו", "כולי", "עלמא", "לאפדנייהו", "לסוף", "אתו", "חיטי", "אמר", "להו", "רב", "נחמן", "דינא", "הוא", "דהדרי", "אפדני", "למרייהו"]
def paragraph13 : List String := ["התם", "נמי", "זביני", "בטעות", "הוו", "דאיגלאי", "מילתא", "דארבא", "בעקולי", "הוה", "קיימא"]
def paragraph14 : List String := ["אי", "הכי", "היינו", "דאמר", "ליה", "רמי", "בר", "שמואל", "לרב", "נחמן", "אם", "כן", "נמצאת", "מכשילן", "לעתיד", "לבא", "אמר", "ליה", "אטו", "כל", "יומא", "בצורתא", "שכיחא", "אמר", "ליה", "אין", "בצורתא", "בנהרדעא", "משכח", "שכיחא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev returns (mistaken : Bool) := mistaken

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  if p = «rami-b-shmuel» then decide ((words.drop 37).take 3 = ["רמי", "בר", "שמואל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rami-b-shmuel» = true ∧
     (words.drop 16).take 5 = ["דינא", "הוא", "דהדרי", "אפדני", "למרייהו"]) ∧
    (returns m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rami-b-shmuel» = true ∧
     (words.drop 23).take 3 = ["זביני", "בטעות", "הוו"]) ∧
    (returns false = false ∧ (returns a = returns b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NehardeaDroughtSales
