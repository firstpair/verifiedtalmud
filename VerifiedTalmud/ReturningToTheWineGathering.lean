import VerifiedTalmud.Catalog
/-! 102a:6–7. Fix food requiring a concluding blessing in place and a group that returns. Track the opening blessing on return only. Take wine as requiring a concluding blessing in place. Rav Hisda’s supporting baraita allows return without renewal even if everyone left. -/
namespace Talmud.ReturningToTheWineGathering
open Catalog

def paragraph6 : List String := ["דאפילו", "דברים", "שטעונין", "ברכה", "לאחריהן", "במקומן", "טעמא", "דהניחו", "מקצת", "חברים", "אבל", "לא", "הניחו", "מקצת", "חברים", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה"]
def paragraph7 : List String := ["תניא", "כוותיה", "דרב", "חסדא", "חברים", "שהיו", "מסובין", "לשתות", "יין", "ועקרו", "רגליהן", "וחזרו", "אין", "צריכין", "לברך"]

def words : List String := paragraph6 ++ paragraph7
abbrev renew (hisda remained : Bool) := !hisda && !remained

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 27).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 15 = ["אבל", "לא", "הניחו", "מקצת", "חברים", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה"]) ∧
    (renew false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 25).take 15 = ["תניא", "כוותיה", "דרב", "חסדא", "חברים", "שהיו", "מסובין", "לשתות", "יין", "ועקרו", "רגליהן", "וחזרו", "אין", "צריכין", "לברך"]) ∧
    (renew true r ≠ renew false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReturningToTheWineGathering
