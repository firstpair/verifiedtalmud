import VerifiedTalmud.Catalog
/-! 3a:6–7. Three generations below him, three below her and three above her. The flags mark his own blood relatives and the closer of them; his daughters come first, then his sister and mother’s sister, his own relatives but less close. -/
namespace Talmud.GenerationsListedInTheMishna
open Catalog

def paragraph6 : List String := ["ואיידי", "דתנא", "שלשה", "דורות", "למטה", "דידיה", "תנא", "נמי", "שלשה", "דורות", "למטה", "דידה", "ואיידי", "דתנא", "שלשה", "דורות", "למטה", "דידה", "תנא", "שלשה", "דורות", "למעלה", "דידה"]
def paragraph7 : List String := ["ותנא", "אחותו", "ואחות", "אמו", "דקרובי", "עצמו", "ואיידי", "דאיירי", "באיסור", "אחוה", "תנא", "אחות", "אשתו", "ובדין", "הוא", "דליקדמה", "לכלתו", "מקמי", "אשת", "אחיו", "שלא", "היה", "בעולמו", "דלא", "משום", "קורבא", "הוא", "דאסירא", "אלא", "איידי", "דאיירי", "באיסור", "אחוה", "תנא", "אשת", "אחיו", "שלא", "היה", "בעולמו", "והדר", "תנא", "כלתו"]

def words : List String := paragraph6 ++ paragraph7
abbrev listed (hisBelow herBelow herAbove : Nat) : Nat := hisBelow + herBelow + herAbove
abbrev listedEarlier (ownBlood closer : Bool) := ownBlood && closer

theorem textualCase (a b c : Nat) :
    ((words.drop 2).take 4 = ["שלשה", "דורות", "למטה", "דידיה"]) ∧
    (a = 3 → b = 3 → c = 3 → listed a b c = 9) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

theorem consequence (c : Bool) :
    ((words.drop 23).take 6 = ["ותנא", "אחותו", "ואחות", "אמו", "דקרובי", "עצמו"]) ∧
    (listedEarlier true true = true ∧ listedEarlier false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GenerationsListedInTheMishna
