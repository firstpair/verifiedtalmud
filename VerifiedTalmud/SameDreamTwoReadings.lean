import VerifiedTalmud.Catalog
/-! 56a:14–15. The flags record that the dreamer paid and that both dreamed the same dream. Abaye, who paid, was told he would be king; Rava, who did not, was told of loss. Two doves mean two wives divorced; two turnips two blows; four in all. -/
namespace Talmud.SameDreamTwoReadings
open Catalog

def paragraph14 : List String := ["אמרי", "ליה", "חזינן", "בר", "חמרא", "דקאי", "אאיסדן", "ונוער", "לאביי", "אמר", "ליה", "מלכא", "הוית", "וקאי", "אמורא", "עלך", "לרבא", "א\"ל", "פטר", "חמור", "גהיט", "מתפילך", "א\"ל", "לדידי", "חזי", "לי", "ואיתיה", "אמר", "ליה", "וא\"ו", "דפטר", "חמור", "ודאי", "גהיט", "מתפילך"]
def paragraph15 : List String := ["לסוף", "אזל", "רבא", "לחודיה", "לגביה", "אמר", "ליה", "חזאי", "דשא", "ברייתא", "דנפל", "אמר", "ליה", "אשתך", "שכבא", "אמר", "ליה", "חזיא", "ככי", "ושני", "דנתור", "א\"ל", "בנך", "ובנתך", "שכבן", "אמר", "ליה", "חזאי", "תרתי", "יוני", "דפרחן", "א\"ל", "תרי", "נשי", "מגרשת", "אמר", "ליה", "חזאי", "תרי", "גרגלידי", "דלפתא", "אמר", "ליה", "תרין", "קולפי", "בלעת", "אזל", "רבא", "ההוא", "יומא", "ויתיב", "בי", "מדרשא", "כוליה", "יומא", "אשכח", "הנהו", "תרי", "סגי", "נהורי", "דהוו", "קמנצו", "בהדי", "הדדי", "אזל", "רבא", "לפרוקינהו", "ומחוהו", "לרבא", "תרי", "דלו", "למחוייה", "אחריתי", "אמר", "מסתיי", "תרין", "חזאי"]

def words : List String := paragraph14 ++ paragraph15
abbrev favorable (paid sameDream : Bool) : Bool := paid && sameDream
abbrev omens (doves turnips : Nat) : Nat := doves + turnips

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 4 = ["לאביי", "אמר", "ליה", "מלכא"]) else
  if p = «rava» then decide ((words.drop 36).take 3 = ["אזל", "רבא", "לחודיה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["מלכא", "הוית", "וקאי", "אמורא", "עלך"]) ∧
    (favorable true true = true ∧ favorable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d t : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 62).take 4 = ["חזאי", "תרתי", "יוני", "דפרחן"]) ∧
    (d = 2 → t = 2 → omens d t = 4) := by
  refine ⟨by decide, ?_⟩
  unfold omens
  omega

end Talmud.SameDreamTwoReadings
