import VerifiedTalmud.Catalog
/-! 133b:3–4. The first flag marks a gentile partner, the second that the partner sits by the cash box. When a priest sits there people say the butcher merely trusts him, so the partnership must be marked. The flags are as before. A Jew does not entrust his money to a gentile, so one sitting at the cash box is known to be a partner. -/
namespace Talmud.GentileAtTheCashBox
open Catalog

def paragraph3 : List String := ["אלא", "הכא", "במאי", "עסקינן", "דיתיב", "עובד", "כוכבים", "אכספתא", "דכותה", "גבי", "כהן", "דיתיב", "אכספתא", "אמאי", "צריך", "לרשום", "אמרי", "המוני", "הימניה", "עובד", "כוכבים", "נמי", "אמרי", "המוני", "הימניה"]
def paragraph4 : List String := ["אין", "אמונה", "בעובד", "כוכבים", "איבעית", "אימא", "סתם", "עובד", "כוכבים", "מפעא", "פעי"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustMark (gentilePartner atCashBox : Bool) := atCashBox && !gentilePartner

theorem textualCase (g : Bool) :
    ((words.drop 8).take 5 = ["דכותה", "גבי", "כהן", "דיתיב", "אכספתא"]) ∧
    (mustMark false true = true ∧ mustMark g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    ((words.drop 25).take 4 = ["אין", "אמונה", "בעובד", "כוכבים"]) ∧
    (mustMark true a = false ∧ mustMark false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GentileAtTheCashBox
