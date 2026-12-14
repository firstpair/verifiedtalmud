import VerifiedTalmud.Catalog
/-! 47a:4–5. The flags record each party pulling the other’s animal after prices were fixed for both. The speaker is Rav Adda bar Ahavah, whose namesakes are not distinguished here. Only the cow was pulled in the case described. -/
namespace Talmud.CowForDonkeyExchange
open Catalog

def paragraph4 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "תא", "שמע", "הרי", "שהיה", "תופש", "פרתו", "ועומד", "ובא", "חבירו", "ואמר", "לו", "פרתך", "למה", "לחמור", "אני", "צריך", "יש", "לי", "חמור", "שאני", "נותן", "לך", "פרתך", "בכמה", "בכך", "וכך", "חמורך", "בכמה", "בכך", "וכך"]
def paragraph5 : List String := ["משך", "בעל", "החמור", "את", "הפרה", "ולא", "הספיק", "בעל", "הפרה", "למשוך", "את", "החמור", "עד", "שמת", "החמור", "לא", "קנה", "בעל", "החמור", "את", "הפרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev acquired (pulledCow pulledDonkey : Bool) := pulledCow && pulledDonkey

theorem textualCase (a b : Bool) :
    ((words.drop 21).take 6 = ["יש", "לי", "חמור", "שאני", "נותן", "לך"]) ∧
    (acquired a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 50).take 6 = ["לא", "קנה", "בעל", "החמור", "את", "הפרה"]) ∧
    (acquired a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CowForDonkeyExchange
