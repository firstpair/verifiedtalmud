import VerifiedTalmud.Catalog
/-! 139a:4–5. Removed stands for the disappearance of corrupt officials and justice for the righteousness in Ulla’s statement. Formalize necessary conditions only. A valuation with the conditions met and neither outcome asserted witnesses the limits of the two implications. -/
namespace Talmud.TwoNecessaryConditionsInTheIsaiahReadings
open Catalog

def paragraph4 : List String := ["ואין", "הקב\"ה", "משרה", "שכינתו", "על", "ישראל", "עד", "שיכלו", "שופטים", "ושוטרים", "רעים", "מישראל", "שנאמר", "(ישעיהו", "א,", "כה)", "ואשיבה", "ידי", "עליך", "ואצרוף", "כבור", "סגיך", "ואסירה", "כל", "בדיליך", "ואשיבה", "שופטיך", "כבראשונה", "ויועציך", "כבתחלה", "וגו'"]
def paragraph5 : List String := ["אמר", "עולא", "אין", "ירושלים", "נפדה", "אלא", "בצדקה", "שנאמר", "(ישעיהו", "א,", "כז)", "ציון", "במשפט", "תפדה", "ושביה", "בצדקה"]

def words : List String := paragraph4 ++ paragraph5
abbrev compatible (presence redeemed removed justice : Bool) := (presence → removed) ∧ (redeemed → justice)
abbrev reading := («ulla»,«isaiah»)

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 13).take 1 = ["(ישעיהו"]) else
  if p = «ulla» then decide ((words.drop 32).take 1 = ["עולא"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «isaiah» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 6 = ["עד", "שיכלו", "שופטים", "ושוטרים", "רעים", "מישראל"] ∧
     (words.drop 31).take 7 = ["אמר", "עולא", "אין", "ירושלים", "נפדה", "אלא", "בצדקה"]) ∧
    (compatible true true x y ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 31).take 7 = ["אמר", "עולא", "אין", "ירושלים", "נפדה", "אלא", "בצדקה"] ∧
     (words.drop 39).take 8 = ["(ישעיהו", "א,", "כז)", "ציון", "במשפט", "תפדה", "ושביה", "בצדקה"]) ∧
    (reading = («ulla»,«isaiah») ∧ compatible false false true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoNecessaryConditionsInTheIsaiahReadings
