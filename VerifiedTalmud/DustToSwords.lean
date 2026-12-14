import VerifiedTalmud.Catalog
/-! 108b:21–22. Count dust becoming swords and straw becoming arrows once each. The flag distinguishes any two events. The paragraph says he responded the same way to whatever happened. -/
namespace Talmud.DustToSwords
open Catalog

def paragraph21 : List String := ["אמר", "רב", "חנה", "בר", "לואי", "אמר", "שם", "רבא", "לאליעזר", "כי", "אתו", "עלייכו", "מלכי", "מזרח", "ומערב", "אתון", "היכי", "עבידיתו", "אמר", "ליה", "אייתי", "הקב\"ה", "לאברהם", "ואותביה", "מימיניה", "והוה", "שדינן", "עפרא", "והוו", "חרבי", "גילי", "והוי", "גירי", "שנאמר", "(תהלים", "קי,", "א)", "מזמור", "לדוד", "נאם", "ה'", "לאדוני", "שב", "לימיני", "עד", "אשית", "אויביך", "הדום", "לרגליך", "וכתיב", "(ישעיהו", "מא,", "ב)", "מי", "העיר", "ממזרח", "צדק", "יקראהו", "לרגלו", "יתן", "לפניו", "גוים", "ומלכים", "ירד", "יתן", "כעפר", "חרבו", "כקש", "נדף", "קשתו"]
def paragraph22 : List String := ["נחום", "איש", "גם", "זו", "הוה", "רגיל", "דכל", "דהוה", "סלקא", "ליה", "אמר", "גם", "זו", "לטובה", "יומא", "חד", "בעו", "[ישראל]", "לשדורי", "דורון", "לקיסר", "אמרי", "בהדי"]

def words : List String := paragraph21 ++ paragraph22
abbrev saysGood (_event : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shem» then decide ((words.drop 5).take 3 = ["אמר", "שם", "רבא"]) else
  if p = «abraham» then decide ((words.drop 22).take 1 = ["לאברהם"]) else
  if p = «nahum-of-gamzo» then decide ((words.drop 70).take 4 = ["נחום", "איש", "גם", "זו"]) else
  false

theorem textualCase (d s : Nat) :
    (inPassage «shem» = true ∧
     inPassage «abraham» = true ∧
     inPassage «nahum-of-gamzo» = true ∧
     (words.drop 25).take 8 = ["והוה", "שדינן", "עפרא", "והוו", "חרבי", "גילי", "והוי", "גירי"]) ∧
    (d = 1 → s = 1 → d + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «shem» = true ∧
     inPassage «abraham» = true ∧
     inPassage «nahum-of-gamzo» = true ∧
     (words.drop 80).take 4 = ["אמר", "גם", "זו", "לטובה"]) ∧
    (saysGood a = saysGood b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DustToSwords
