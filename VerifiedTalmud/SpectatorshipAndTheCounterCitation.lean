import VerifiedTalmud.Catalog
/-! 18b:5–6. Track only the reasons for permission stated in the countercitation. The passage raises an apparent contradiction. In the second venue the stated public purpose must be joined to the person remaining outside the counted group. -/
namespace Talmud.SpectatorshipAndTheCounterCitation
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "ההולך", "לאיצטדינין", "ולכרקום", "וראה", "שם", "את", "הנחשים", "ואת", "החברין", "בוקיון", "ומוקיון", "ומוליון", "ולוליון", "בלורין", "סלגורין", "הרי", "זה", "מושב", "לצים", "ועליהם", "הכתוב", "אומר", "(תהלים", "א,", "א)", "אשרי", "האיש", "אשר", "לא", "הלך", "וגו'", "כי", "אם", "בתורת", "ה'", "חפצו", "הא", "למדת.", "שדברים", "הללו", "מביאין", "את", "האדם", "לידי", "ביטול", "תורה"]
def paragraph6 : List String := ["ורמינהי", "[הולכין]", "לאיצטדינין", "מותר", "מפני", "שצווח", "ומציל", "ולכרקום", "מותר", "מפני", "ישוב", "מדינה", "ובלבד", "שלא", "יתחשב", "עמהם", "ואם", "נתחשב", "עמהם", "אסור", "קשיא", "איצטדינין", "אאיצטדינין", "קשיא", "כרקום", "אכרקום"]

def words : List String := paragraph5 ++ paragraph6
abbrev asserted (stadium rescue civic counted : Bool) := if stadium then rescue else civic && !counted

theorem textualCase  :
    ((words.drop 17).take 4 = ["הרי", "זה", "מושב", "לצים"] ∧
     (words.drop 40).take 8 = ["שדברים", "הללו", "מביאין", "את", "האדם", "לידי", "ביטול", "תורה"] ∧
     (words.drop 50).take 5 = ["לאיצטדינין", "מותר", "מפני", "שצווח", "ומציל"]) ∧
    (asserted true true false false = true ∧ asserted true false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c m : Bool) :
    ((words.drop 55).take 9 = ["ולכרקום", "מותר", "מפני", "ישוב", "מדינה", "ובלבד", "שלא", "יתחשב", "עמהם"] ∧
     (words.drop 64).take 4 = ["ואם", "נתחשב", "עמהם", "אסור"]) ∧
    (asserted false false c m = true ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.SpectatorshipAndTheCounterCitation
