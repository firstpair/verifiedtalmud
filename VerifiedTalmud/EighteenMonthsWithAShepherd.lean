import VerifiedTalmud.Catalog
/-! 5b:2–4. Eighteen months are a year and a half. The flags record that he would permit blemishes others do not know and that people would compare other blemishes to them. -/
namespace Talmud.EighteenMonthsWithAShepherd
open Catalog

def paragraph2 : List String := ["יתיר", "בכורות", "אל", "יתיר", "מאי", "טעמא", "אילימא", "משום", "דלא", "חכים", "הא", "קא", "אמרינן", "דחכים", "טובא", "אלא", "משום", "דלא", "בקיע", "במומי"]
def paragraph3 : List String := ["והאמר", "רב", "שמונה", "עשר", "חדשים", "גדלתי", "אצל", "רועה", "בהמה", "לידע", "איזה", "מום", "קבוע", "ואיזה", "מום", "עובר", "אלא", "לחלק", "לו", "כבוד", "לרבה", "בר", "חנה"]
def paragraph4 : List String := ["ואיבעית", "אימא", "משום", "הא", "גופיה", "דרב", "בקיע", "במומי", "טפי", "ושרי", "מומי", "דלא", "ידעי", "אינשי", "ואמרי", "כי", "האי", "גוונא", "שרא", "רב", "ואתו", "למשרי", "מום", "עובר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev riskOfError (expertPermitsRareBlemish peopleCompare : Bool) := expertPermitsRareBlemish && peopleCompare

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 20).take 3 = ["והאמר", "רב", "שמונה"]) else
  if p = «rabbah-b-hanah» then decide ((words.drop 40).take 3 = ["לרבה", "בר", "חנה"]) else
  false

theorem textualCase (months : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-b-hanah» = true ∧
     (words.drop 22).take 7 = ["שמונה", "עשר", "חדשים", "גדלתי", "אצל", "רועה", "בהמה"]) ∧
    (months = 18 → months = 12 + 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-b-hanah» = true ∧
     (words.drop 63).take 4 = ["ואתו", "למשרי", "מום", "עובר"]) ∧
    (riskOfError e c = true ↔ e = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.EighteenMonthsWithAShepherd
