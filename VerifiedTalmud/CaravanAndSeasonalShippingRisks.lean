import VerifiedTalmud.Catalog
/-! 116b:5–9. Assume the caravan agreement. The number of other animals does not turn the replacement into a right to cash. The reply distinguishes care for one animal from care for two. Under the weight convention, each unit of cargo bears the same charge. For the distinct replacement agreement, restrict the example to the two customary distances. Two ropes qualify in Tishrei but not in Nisan. -/
namespace Talmud.CaravanAndSeasonalShippingRisks
open Catalog

def paragraph5 : List String := ["רשאין", "החמרין", "להתנות", "שכל", "מי", "שיאבד", "לו", "חמורו", "יעמיד", "לו", "חמור", "אחר", "בכוסיא", "אין", "מעמידין", "שלא", "בכוסיא", "מעמידין", "לו", "ואם", "אמר", "תנו", "לי", "ואני", "אשמור", "אין", "שומעין", "לו"]
def paragraph6 : List String := ["פשיטא", "לא", "צריכא", "דאית", "ליה", "חמרא", "אחרינא", "מהו", "דתימא", "הא", "קא", "מינטר", "ליה", "קמ\"ל", "שאני", "נטירותא", "דחד", "מנטירותא", "דבי", "תרי:"]
def paragraph7 : List String := ["ת\"ר", "ספינה", "שהיתה", "מהלכת", "בים", "עמד", "עליה", "נחשול", "לטובעה", "והקילו", "ממשאה", "מחשבין", "לפי", "משאוי", "ואין", "מחשבין", "לפי", "ממון", "ולא", "ישנו", "ממנהג", "הספנים"]
def paragraph8 : List String := ["ורשאין", "הספנים", "להתנות", "שכל", "מי", "שאבדה", "לו", "ספינה", "יעמיד", "לו", "ספינה", "אחרת", "אבדה", "לו", "בכוסיא", "אין", "מעמידין", "שלא", "בכוסיא", "מעמידין", "לו", "ואי", "פירש", "למקום", "שאין", "הספינות", "הולכין", "אין", "מעמידין"]
def paragraph9 : List String := ["פשיטא", "לא", "צריכא", "דבניסן", "מרחקי", "חד", "אשלא", "ובתשרי", "מרחקי", "תרי", "אשלי", "וקא", "אזיל", "ביומי", "ניסן", "למקום", "תשרי", "מהו", "דתימא", "דוושיה", "נקיט", "ואזיל", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def replacement (negligent money : Bool) := !negligent && !money
def route (tishrei : Bool) : Nat := if tishrei then 2 else 1
def replacesShip (tishrei : Bool) (ropes : Nat) (negligent : Bool) :=
  ropes == route tishrei && !negligent
def weightShares (a b unit : Nat) := (a*unit,b*unit)

theorem textualCase (fault : Bool) :
    ((words.drop 3).take 9 = ["שכל", "מי", "שיאבד", "לו", "חמורו", "יעמיד", "לו", "חמור", "אחר"] ∧
     (words.drop 12).take 3 = ["בכוסיא", "אין", "מעמידין"] ∧
     (words.drop 21).take 7 = ["תנו", "לי", "ואני", "אשמור", "אין", "שומעין", "לו"] ∧
     (words.drop 42).take 6 = ["שאני", "נטירותא", "דחד", "מנטירותא", "דבי", "תרי:"]) ∧
    ((replacement fault false ≠ replacement fault true ↔ fault = false) ∧ replacement fault true = false) := by
  refine ⟨by decide, ?_⟩
  cases fault <;> decide

theorem consequence (a b u : Nat) :
    ((words.drop 59).take 7 = ["מחשבין", "לפי", "משאוי", "ואין", "מחשבין", "לפי", "ממון"] ∧
     (words.drop 66).take 4 = ["ולא", "ישנו", "ממנהג", "הספנים"] ∧
     (words.drop 93).take 6 = ["למקום", "שאין", "הספינות", "הולכין", "אין", "מעמידין"] ∧
     (words.drop 102).take 8 = ["דבניסן", "מרחקי", "חד", "אשלא", "ובתשרי", "מרחקי", "תרי", "אשלי"]) ∧
    ((weightShares a b u).1 + (weightShares a b u).2 = (a+b)*u ∧ replacesShip true 2 false = true ∧ replacesShip false 2 false = false) := by
  refine ⟨by decide, ?_⟩
  simp [weightShares, Nat.add_mul, replacesShip, route]

end Talmud.CaravanAndSeasonalShippingRisks
