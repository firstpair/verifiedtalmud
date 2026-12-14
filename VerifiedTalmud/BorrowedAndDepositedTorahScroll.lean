import VerifiedTalmud.Catalog
/-! 29b:10–11. The first flag says the holder is a borrower; the second that the owner consents. Without consent a borrower may not lend it on. A new scroll every thirty days, an old one every twelve months. A month is counted as thirty days for the comparison. -/
namespace Talmud.BorrowedAndDepositedTorahScroll
open Catalog

def paragraph10 : List String := ["ת\"ר", "השואל", "ספר", "תורה", "מחבירו", "הרי", "זה", "לא", "ישאילנו", "לאחר", "פותחו", "וקורא", "בו", "ובלבד", "שלא", "ילמוד", "בו", "בתחלה", "ולא", "יקרא", "אחר", "עמו"]
def paragraph11 : List String := ["וכן", "המפקיד", "ס\"ת", "אצל", "חבירו", "גוללו", "כל", "שנים", "עשר", "חדש", "פותחו", "וקורא", "בו", "אם", "בשבילו", "פתחו", "אסור", "סומכוס", "אומר", "בחדש", "שלשים", "יום", "בישן", "שנים", "עשר", "חדש", "ר\"א", "בן", "יעקב", "אומר", "אחד", "זה", "ואחד", "זה", "שנים", "עשר", "חדש:"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayLendOn (isBorrower ownerConsents : Bool) := !isBorrower || ownerConsents
abbrev rollingInterval (isNew : Bool) (daysPerMonth : Nat) : Nat := cond isNew daysPerMonth (12 * daysPerMonth)

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 39).take 2 = ["סומכוס", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 1).take 9 = ["השואל", "ספר", "תורה", "מחבירו", "הרי", "זה", "לא", "ישאילנו", "לאחר"]) ∧
    (mayLendOn true c = c ∧ mayLendOn false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 41).take 7 = ["בחדש", "שלשים", "יום", "בישן", "שנים", "עשר", "חדש"]) ∧
    (m = 30 → rollingInterval false m = 12 * rollingInterval true m) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.BorrowedAndDepositedTorahScroll
