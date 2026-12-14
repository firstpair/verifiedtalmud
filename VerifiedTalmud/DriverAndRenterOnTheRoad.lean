import VerifiedTalmud.Catalog
/-! 65a:13–15. Abaye: even granting the renter the right to place a jug, a driver never deducts for an unused jug; hence the jug is not part of the hire. The flags mark the renter’s right to place a jug and a driver deducting for an unused jug; the jug counts in the hire only with both. Parties: 0 the driver, 1 the renter. Rav Pappa: where buying on the way takes effort, the driver, whose way it is to buy, may refuse; the renter, who does not, may not refuse. The flag marks that buying needs effort. -/
namespace Talmud.DriverAndRenterOnTheRoad
open Catalog

def paragraph13 : List String := ["אמר", "אביי", "נהי", "דלגין", "דינא", "הוא", "לאותובי", "מיהא", "אי", "לא", "מותיב", "ליה", "מי", "אמרינן", "ליה", "נכי", "ליה", "אגרא", "דלגינתו"]
def paragraph14 : List String := ["ה\"ד", "אי", "דשכיח", "למזבן", "חמר", "נמי", "לעכב", "ואי", "דלא", "שכיח", "למזבן", "שוכר", "נמי", "לא", "לעכב"]
def paragraph15 : List String := ["אמר", "רב", "פפא", "לא", "צריכא", "דשכיח", "למיטרח", "ולמזבן", "מאונא", "לאונא", "חמר", "דרכיה", "למיטרח", "ולמזבן", "שוכר", "לאו", "דרכיה", "למיטרח", "ולמזבן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev partOfHire (rightToPlace driverDeducts : Bool) : Bool := rightToPlace && driverDeducts
abbrev mayRefuse (party : Nat) (buyingNeedsEffort : Bool) : Bool := party == 0 || !buyingNeedsEffort

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 34).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 11 = ["אי", "לא", "מותיב", "ליה", "מי", "אמרינן", "ליה", "נכי", "ליה", "אגרא", "דלגינתו"]) ∧
    (partOfHire r d = true ↔ (r = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 44).take 9 = ["חמר", "דרכיה", "למיטרח", "ולמזבן", "שוכר", "לאו", "דרכיה", "למיטרח", "ולמזבן"]) ∧
    ((mayRefuse 0 e = true) ∧ (mayRefuse 1 e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DriverAndRenterOnTheRoad
