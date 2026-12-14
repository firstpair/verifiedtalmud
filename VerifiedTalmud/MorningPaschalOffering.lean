import VerifiedTalmud.Catalog
/-! 108a:2–4. The flags record slaughter in the morning or in the afternoon of the fourteenth. The cited view validates both. Use ordered instants for yesterday’s evening, the morning and today’s evening. -/
namespace Talmud.MorningPaschalOffering
open Catalog

def paragraph2 : List String := ["רב", "ששת", "הוה", "יתיב", "בתעניתא", "כל", "מעלי", "יומא", "דפסחא", "נימא", "קא", "סבר", "רב", "ששת", "סמוך", "למנחה", "גדולה", "תנן", "ומשום", "פסחא", "הוא", "דילמא", "מימשך", "ואתי", "לאימנועי", "מלמעבד", "פיסחא", "הוא"]
def paragraph3 : List String := ["וסבר", "לה", "כי", "הא", "דאמר", "רבי", "אושעיא", "אמר", "ר\"א", "מכשיר", "היה", "בן", "בתירא", "בפסח", "ששחטו", "שחרית", "בארבעה", "עשר", "לשמו", "ומצפרא", "זמן", "פסחא", "הוא", "דכולי", "יומא", "חזי", "לפסחא"]
def paragraph4 : List String := ["דסבר", "(שמות", "יב,", "ו)", "בין", "הערבים", "בין", "ערב", "דאתמול", "לערב", "דהאידנא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev validTime (morning afternoon : Bool) := morning || afternoon

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 1 = ["ששת"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 34).take 1 = ["אושעיא"]) else
  false

theorem textualCase (m a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 41).take 6 = ["בפסח", "ששחטו", "שחרית", "בארבעה", "עשר", "לשמו"]) ∧
    (validTime m a = true ↔ m = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

theorem consequence (y m t : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 61).take 5 = ["בין", "ערב", "דאתמול", "לערב", "דהאידנא"]) ∧
    (y < m → m < t → y < t ∧ y < m ∧ m < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MorningPaschalOffering
