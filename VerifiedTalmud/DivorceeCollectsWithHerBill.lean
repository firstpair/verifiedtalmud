import VerifiedTalmud.Catalog
/-! 89b:5–6. The flags mark that the woman produces her bill of divorce and that we fear she will collect twice. Rav lets her collect the main sum with the bill; the challenge is the fear of a second collection. Rav Kahana, who asks with Rav Asi, is left unnamed under the project rule for plain Rav Kahana. The flags mark that he divorced her near his death and that the divorce was not made known. Then he caused his own loss, and she may collect. -/
namespace Talmud.DivorceeCollectsWithHerBill
open Catalog

def paragraph5 : List String := ["אמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "לדידך", "דאמרת", "גט", "גובה", "עיקר", "אלמנה", "מן", "הנשואין", "במאי", "גביא", "בעדי", "מיתה", "וליחוש", "דלמא", "גירשה", "ומפקא", "לגיטא", "וגביא", "ביה", "ביושבת", "תחת", "בעלה"]
def paragraph6 : List String := ["ודלמא", "סמוך", "למיתה", "גירשה", "איהו", "הוא", "דאפסיד", "אנפשיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev collectsMain (producesGet fearsDouble : Bool) : Bool := producesGet && !fearsDouble
abbrev ownLoss (nearDeath unrecorded : Bool) : Bool := nearDeath && unrecorded

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 4).take 2 = ["ורב", "אסי"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["לרב"]) else
  false

theorem textualCase (g f : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 3 = ["גט", "גובה", "עיקר"]) ∧
    (collectsMain g f = true ↔ g = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

theorem consequence (n u : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 4 = ["איהו", "הוא", "דאפסיד", "אנפשיה"]) ∧
    (ownLoss n u = true ↔ n = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases u <;> decide

end Talmud.DivorceeCollectsWithHerBill
