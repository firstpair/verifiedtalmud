import VerifiedTalmud.Catalog
/-! 33b:2–4. The flags say he intended the mitzva and that he blew for music. Rava rules that blowing for music fulfills; the mishna excludes only one acting unawares, who neither intends nor plays. The flags say the blower intends for the hearer and that he blows for himself. Rabbi Zeira had his attendant intend for him, since a blower intending only for himself does not discharge the hearer. -/
namespace Talmud.AttendantMustIntendForMe
open Catalog

def paragraph2 : List String := ["והמתעסק", "לא", "יצא:", "הא", "תוקע", "לשיר", "יצא", "לימא", "מסייע", "ליה", "לרבא", "דאמר", "רבא", "התוקע", "לשיר", "יצא", "דלמא", "תוקע", "לשיר", "נמי", "מתעסק", "קרי", "ליה:"]
def paragraph3 : List String := ["והשומע", "מן", "המתעסק", "לא", "יצא:", "אבל", "השומע", "מן", "המשמיע", "לעצמו", "מאי", "יצא", "לימא", "תיהוי", "תיובתיה", "דרבי", "זירא", "דאמר", "ליה", "רבי", "זירא", "לשמעיה", "איכוון", "ותקע", "לי"]
def paragraph4 : List String := ["דלמא", "איידי", "דתנא", "רישא", "מתעסק", "תנא", "סיפא", "נמי", "מתעסק:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fulfills (intent forMusic : Bool) : Bool := intent || forMusic
abbrev hearerFulfills (forHearer blowsForHimself : Bool) : Bool := forHearer
abbrev askedBy : Person := «rav-zera»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["דאמר", "רבא"]) else
  if p = «rav-zera» then decide ((words.drop 38).take 2 = ["דרבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 11).take 5 = ["דאמר", "רבא", "התוקע", "לשיר", "יצא"]) ∧
    (fulfills false true = true ∧ fulfills false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 45).take 3 = ["איכוון", "ותקע", "לי"]) ∧
    (askedBy = «rav-zera» ∧ hearerFulfills false s = false ∧ hearerFulfills true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AttendantMustIntendForMe
