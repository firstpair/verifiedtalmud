import VerifiedTalmud.Catalog
/-! 24a:9–12. Assume a mother will not abandon her own offspring when it is present. None leaves the relationship unsettled. The first coordinate records the exemption for future offspring. Read similarly as linking that conclusion alone. -/
namespace Talmud.NursingAndCertaintyOfMaternity
open Catalog

def paragraph9 : List String := ["ת\"ש", "נכנס", "בתוך", "עדרו", "וראה", "את", "המבכירות", "מניקות", "ואת", "שאינן", "מבכירות", "מניקות", "אינו", "חושש", "שמא", "בנה", "של", "זו", "בא", "לו", "אצל", "זו", "או", "שמא", "בנה", "של", "זו", "בא", "לו", "אצל", "זו"]
def paragraph10 : List String := ["אמאי", "ליחוש", "דלמא", "רחומי", "רחים", "במקום", "דידה", "לא", "שבקא", "דידה", "ומרחמא", "דלא", "דידה"]
def paragraph11 : List String := ["ת\"ש", "דבר", "בחזקתו", "[וכן]", "כו'", "מאי", "לאו", "רישא", "דומיא", "דסיפא", "מה", "סיפא", "ודאי", "דידה", "אף", "רישא", "ודאי", "דידה"]
def paragraph12 : List String := ["מידי", "איריא", "האי", "כדאיתא", "והאי", "כדאיתא", "ומאי", "וכן", "אפטורה", "דבכורה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev inference (ownPresent : Bool) : Bool × Option Bool := (true, if ownPresent then some true else none)

theorem textualCase (p : Bool) :
    ((words.drop 4).take 4 = ["וראה", "את", "המבכירות", "מניקות"] ∧
     (words.drop 36).take 8 = ["במקום", "דידה", "לא", "שבקא", "דידה", "ומרחמא", "דלא", "דידה"]) ∧
    ((inference p).2 = some true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 54).take 8 = ["מה", "סיפא", "ודאי", "דידה", "אף", "רישא", "ודאי", "דידה"] ∧
     (words.drop 68).take 4 = ["ומאי", "וכן", "אפטורה", "דבכורה"]) ∧
    ((inference false).1 = (inference true).1 ∧ (inference false).2 ≠ (inference true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NursingAndCertaintyOfMaternity
