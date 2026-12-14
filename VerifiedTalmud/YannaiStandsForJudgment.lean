import VerifiedTalmud.Catalog
/-! 19a:16–17. The first flag marks a king, the second a king of the house of David. The rule follows the incident in which King Yannai’s slave killed a man and the court that summoned the king was struck. Stand on your feet so that they testify about you. Davidic kings judge and are judged; commoners are judged. -/
namespace Talmud.YannaiStandsForJudgment
open Catalog

def paragraph16 : List String := ["אלא", "מלכי", "ישראל", "מ\"ט", "לא", "משום", "מעשה", "שהיה", "דעבדיה", "דינאי", "מלכא", "קטל", "נפשא", "אמר", "להו", "שמעון", "בן", "שטח", "לחכמים", "תנו", "עיניכם", "בו", "ונדוננו", "שלחו", "ליה", "עבדך", "קטל", "נפשא", "שדריה", "להו", "שלחו", "לי'", "תא", "אנת", "נמי", "להכא", "(שמות", "כא,", "כט)", "והועד", "בבעליו", "אמרה", "תורה", "יבא", "בעל", "השור", "ויעמוד", "על", "שורו"]
def paragraph17 : List String := ["אתא", "ויתיב", "א\"ל", "שמעון", "בן", "שטח", "ינאי", "המלך", "עמוד", "על", "רגליך", "ויעידו", "בך", "ולא", "לפנינו", "אתה", "עומד", "אלא", "לפני", "מי", "שאמר", "והיה", "העולם", "אתה", "עומד", "שנאמר", "(דברים", "יט,", "יז)", "ועמדו", "שני", "האנשים", "אשר", "להם", "הריב", "וגו'", "אמר", "לו", "לא", "כשתאמר", "אתה", "אלא", "כמה", "שיאמרו", "חבריך"]

def words : List String := paragraph16 ++ paragraph17
abbrev judged (isKing davidic : Bool) := !isKing || davidic

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((words.drop 15).take 3 = ["שמעון", "בן", "שטח"]) else
  if p = «yannai» then decide ((words.drop 55).take 2 = ["ינאי", "המלך"]) else
  false

theorem textualCase (k d : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «yannai» = true ∧
     (words.drop 8).take 5 = ["דעבדיה", "דינאי", "מלכא", "קטל", "נפשא"]) ∧
    (judged k d = false ↔ (k = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

theorem consequence (k d : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «yannai» = true ∧
     (words.drop 55).take 7 = ["ינאי", "המלך", "עמוד", "על", "רגליך", "ויעידו", "בך"]) ∧
    (judged k true = true ∧ judged false d = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

end Talmud.YannaiStandsForJudgment
