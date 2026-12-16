import VerifiedTalmud.Catalog
/-! 78b:3. It would require that the widow’s previous husband was a priest. The expression identifies the remaining priests as eligible husbands. Under this particular widow rule the High Priest is excluded regardless of the deceased husband’s status. -/
namespace Talmud.WhichPriestsMayTakeAWidow
open Catalog

def words : List String := ["(יחזקאל", "מד,", "כב)", "והאלמנה", "אשר", "תהיה", "אלמנה", "מכהן", "יקחו", "מכהן", "אין", "מישראל", "לא", "הכי", "קאמר", "מכהן", "יקחו", "משאר", "כהנים", "יקחו", "תניא", "נמי", "הכי", "מכהן", "יקחו", "משאר", "כהנים", "יקחו"]

abbrev widow433 (revised high formerPriest : Bool) := !high && (!revised && formerPriest || revised)

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 0).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 3).take 6 = ["והאלמנה", "אשר", "תהיה", "אלמנה", "מכהן", "יקחו"] ∧
     (words.drop 9).take 4 = ["מכהן", "אין", "מישראל", "לא"]) ∧
    (widow433 false false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h f : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 13).take 7 = ["הכי", "קאמר", "מכהן", "יקחו", "משאר", "כהנים", "יקחו"] ∧
     (words.drop 20).take 8 = ["תניא", "נמי", "הכי", "מכהן", "יקחו", "משאר", "כהנים", "יקחו"]) ∧
    (widow433 true h f = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.WhichPriestsMayTakeAWidow
