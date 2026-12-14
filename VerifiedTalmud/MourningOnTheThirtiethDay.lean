import VerifiedTalmud.Catalog
/-! 49a:10–11. The number is the day of the infant’s death. Rav Ashi says all agree that for mourning the thirtieth day counts like the days before it, and Shmuel rules with the lenient view in mourning. The number is the day of the father’s death and the flag says the son brought proof of redemption. Within thirty days he is presumed unredeemed until he brings proof; after thirty, presumed redeemed. Rabbi Yehuda’s view on who is redeemed first is not modeled. -/
namespace Talmud.MourningOnTheThirtiethDay
open Catalog

def paragraph10 : List String := ["אמר", "רב", "אשי", "הכל", "מודים", "לענין", "אבילות", "יום", "שלשים", "כיום", "שלפניו", "ואמר", "שמואל", "הלכה", "כדברי", "המיקל", "באבל:"]
def paragraph11 : List String := ["מתני׳", "מת", "האב", "בתוך", "שלשים", "בחזקת", "שלא", "נפדה", "עד", "שיביא", "ראיה", "שנפדה", "לאחר", "שלשים", "יום", "בחזקת", "שנפדה", "עד", "שיאמרו", "לו", "שלא", "נפדה", "הוא", "לפדות", "ובנו", "לפדות", "הוא", "קודם", "לבנו", "רבי", "יהודה", "אומר", "בנו", "קודמו", "שמצותו", "על", "אביו", "ומצות", "בנו", "עליו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev mourned (dayOfDeath : Nat) : Bool := decide (30 < dayOfDeath)
abbrev presumedRedeemed (fatherDiedOnDay : Nat) (proof : Bool) : Bool := proof || decide (30 < fatherDiedOnDay)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "רב", "אשי", "הכל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 3 = ["ואמר", "שמואל", "הלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 4 = ["רבי", "יהודה", "אומר", "בנו"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 8 = ["הכל", "מודים", "לענין", "אבילות", "יום", "שלשים", "כיום", "שלפניו"]) ∧
    (mourned 30 = false ∧ mourned 29 = false ∧ mourned 31 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 7 = ["מת", "האב", "בתוך", "שלשים", "בחזקת", "שלא", "נפדה"]) ∧
    (presumedRedeemed 20 false = false ∧ presumedRedeemed 20 true = true ∧ presumedRedeemed 40 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MourningOnTheThirtiethDay
