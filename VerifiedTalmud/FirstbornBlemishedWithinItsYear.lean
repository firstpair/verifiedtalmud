import VerifiedTalmud.Catalog
/-! 28a:5–7. A blemish within the first year allows keeping it for the full twelve months, modeled as 365 days; after the first year, only thirty days, granted for the sake of returning a loss to the owner. The baraita allows thirty days after the first year (not even one day by strict law), for the sake of the owner’s loss. -/
namespace Talmud.FirstbornBlemishedWithinItsYear
open Catalog

def paragraph5 : List String := ["נולד", "לו", "מום", "בתוך", "שנתו", "רשאי", "לקיימו", "כל", "י\"ב", "חדש:", "איבעיא", "להו", "היכי", "קאמר", "נולד", "לו", "בתוך", "שנתו", "רשאי", "לקיימו", "כל", "י\"ב", "חדש", "ולאחר", "שנתו", "נמי", "שלשים", "או", "דלמא", "היכא", "דנולד", "בו", "מום", "בתוך", "שנתו", "רשאי", "לקיימו", "כל", "שנים", "עשר", "חדש", "ותו", "לא", "והיכא", "דנולד", "לו", "אחר", "שנתו", "אינו", "רשאי", "לקיימו", "אלא", "שלשים"]
def paragraph6 : List String := ["ת\"ש", "דתניא", "בכור", "בזמן", "הזה", "עד", "שלא", "נראה", "להראותו", "לחכם", "רשאי", "לקיימו", "שתים", "ושלש", "שנים", "ומשנראה", "להראותו", "לחכם", "נולד", "לו", "מום", "בתוך", "שנתו", "רשאי", "לקיימו", "כל", "שנים", "עשר", "חדש"]
def paragraph7 : List String := ["אחר", "שנתו", "אינו", "רשאי", "לקיימו", "אפילו", "יום", "אחד", "ואפילו", "שעה", "אחת", "אבל", "מפני", "השבת", "אבידה", "לבעלים", "אמרו", "רשאי", "לקיימו", "שלשים", "יום"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev daysAllowed (withinYear : Bool) : Nat := if withinYear then 365 else 30

theorem textualCase (d : Nat) :
    ((words.drop 35).take 6 = ["רשאי", "לקיימו", "כל", "שנים", "עשר", "חדש"]) ∧
    (daysAllowed true = 365 ∧ d < 30 → d < daysAllowed true) := by
  refine ⟨by decide, ?_⟩
  simp [daysAllowed] <;> omega

theorem consequence (d : Nat) :
    ((words.drop 98).take 5 = ["אמרו", "רשאי", "לקיימו", "שלשים", "יום"]) ∧
    (daysAllowed false = 30 ∧ d + 30 = d + daysAllowed false) := by
  refine ⟨by decide, ?_⟩
  simp [daysAllowed] <;> omega

end Talmud.FirstbornBlemishedWithinItsYear
