import VerifiedTalmud.Catalog
/-! 6b:10–11. The first flag marks that the handful was offered, the second a death before that. Then it is like all disqualified meal offerings and is burned. Once the handful was offered, the offering has atoned for the doubt it came for, so it is not burned. -/
namespace Talmud.SotaMealOfferingAfterADeath
open Catalog

def paragraph10 : List String := ["קדש", "הקומץ", "ולא", "הספיק", "להקריבו", "עד", "שמת", "הוא", "או", "עד", "שמתה", "היא", "הרי", "היא", "ככל", "המנחות", "ותשרף"]
def paragraph11 : List String := ["קרב", "הקומץ", "ולא", "הספיק", "לאכול", "שירים", "עד", "שמת", "הוא", "או", "עד", "שמתה", "היא", "הרי", "היא", "ככל", "המנחות", "ותאכל", "שעל", "הספק", "באת", "מתחילה", "כיפרה", "ספיקה", "והלכה", "לה"]

def words : List String := paragraph10 ++ paragraph11
abbrev burned (handfulOffered deathBefore : Bool) : Bool := deathBefore && !handfulOffered

theorem textualCase (d : Bool) :
    ((words.drop 12).take 5 = ["הרי", "היא", "ככל", "המנחות", "ותשרף"]) ∧
    (burned false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 35).take 8 = ["שעל", "הספק", "באת", "מתחילה", "כיפרה", "ספיקה", "והלכה", "לה"]) ∧
    (burned true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SotaMealOfferingAfterADeath
