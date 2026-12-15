import VerifiedTalmud.Catalog
/-! 4a:3–4. Everyone: priests, Levites and Israelites, three groups. Though their eating is atonement, the Torah says “you shall eat and be satisfied and bless”, and they ate and were satisfied. The first flag marks sacred food, the second satisfaction. -/
namespace Talmud.PriestsLevitesAndIsraelitesInZimmun
open Catalog

def paragraph3 : List String := ["הכל", "חייבין", "בזימון", "כהנים", "לוים", "וישראלים", "פשיטא", "לא", "צריכא", "דקאכלי", "קדשים", "סד\"א", "(שמות", "כט,", "לג)", "ואכלו", "אותם", "אשר", "כופר", "בהם", "אמר", "רחמנא", "והא", "כפרה", "היא"]
def paragraph4 : List String := ["קמ\"ל", "(דברים", "ח,", "י)", "ואכלת", "ושבעת", "אמר", "רחמנא", "והא", "איתנהו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev groups (xs : List String) : Nat := xs.length
abbrev obligated (eatsSacred satisfied : Bool) : Bool := satisfied

theorem textualCase  :
    ((words.drop 0).take 6 = ["הכל", "חייבין", "בזימון", "כהנים", "לוים", "וישראלים"]) ∧
    (groups ["כהנים", "לוים", "ישראלים"] = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 29).take 5 = ["ואכלת", "ושבעת", "אמר", "רחמנא", "והא"]) ∧
    (obligated a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PriestsLevitesAndIsraelitesInZimmun
