import VerifiedTalmud.Catalog
/-! 3b:4–5. Item 0 is rain, 1 wind, 2 dew, 3 clouds; the flag marks an omission. Leaving out rain sends him back. Clouds and wind are never withheld, so the Sages did not require them and leaving them out does not send him back. -/
namespace Talmud.RainRepeatedWindAndCloudsNot
open Catalog

def paragraph4 : List String := ["בימות", "הגשמים", "לא", "אמר", "משיב", "הרוח", "אין", "מחזירין", "אותו", "לא", "אמר", "מוריד", "הגשם", "מחזירין", "אותו", "ולא", "עוד", "אלא", "אפילו", "אמר", "מעביר", "הרוח", "ומפריח", "הטל", "אין", "מחזירין", "אותו"]
def paragraph5 : List String := ["תנא", "בעבים", "וברוחות", "לא", "חייבו", "חכמים", "להזכיר", "ואם", "בא", "להזכיר", "מזכיר", "מ\"ט", "משום", "דלא", "מיעצרי"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustReturn (item : Nat) (omitted : Bool) : Bool := omitted && decide (item = 0)

theorem textualCase (o : Bool) :
    ((words.drop 9).take 6 = ["לא", "אמר", "מוריד", "הגשם", "מחזירין", "אותו"]) ∧
    (mustReturn 0 o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 28).take 6 = ["בעבים", "וברוחות", "לא", "חייבו", "חכמים", "להזכיר"]) ∧
    (mustReturn 3 o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RainRepeatedWindAndCloudsNot
