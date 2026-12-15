import VerifiedTalmud.Catalog
/-! 97a:13–14. The flags mark that the mule was stolen and that its owner was in the renters’ service. Theft “with the owner” frees the bailee, so the renters are liable only if the owner was not in service; Rava was embarrassed until it emerged they took it out to load it. The flags mark that it died during the borrowed period and during the rented period. The lender claims it died while borrowed, when the borrower bears even accidents; a death while rented does not oblige him. -/
namespace Talmud.StolenWhileTheOwnerServed
open Catalog

def paragraph13 : List String := ["לא", "מיפשע", "פשעו", "בה", "אלא", "איגנובי", "איגנוב", "ומתה", "כדרכה", "בי", "גנב", "הוי", "ואתו", "לקמיה", "דרבא", "וחייבינהו", "אמרו", "ליה", "רבנן", "לרבא", "גניבה", "בבעלים", "היא", "איכסיף", "לסוף", "איגלאי", "מילתא", "דלמיסר", "טעונה", "הוא", "דנפק:"]
def paragraph14 : List String := ["מתני׳", "השואל", "את", "הפרה", "שאלה", "חצי", "יום", "ושכרה", "חצי", "יום", "שאלה", "היום", "ושכרה", "למחר", "שכר", "אחת", "ושאל", "אחת", "ומתה", "המשאיל", "אומר", "שאולה", "מתה", "ביום", "שהיתה", "שאולה", "מתה"]

def words : List String := paragraph13 ++ paragraph14
abbrev renterLiable (stolen ownerInService : Bool) : Bool := stolen && !ownerInService
abbrev borrowerPays (diedWhileBorrowed diedWhileRented : Bool) : Bool := diedWhileBorrowed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 1 = ["דרבא"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 3 = ["גניבה", "בבעלים", "היא"]) ∧
    (renterLiable s o = true ↔ s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (b r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["שאולה", "מתה", "ביום", "שהיתה", "שאולה", "מתה"]) ∧
    (borrowerPays b r = borrowerPays b false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.StolenWhileTheOwnerServed
