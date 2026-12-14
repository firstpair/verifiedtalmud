import VerifiedTalmud.Catalog
/-! 58a:16–17. Attributes are numbered 0 to 4 (greatness, might, glory, victory, majesty) and events in order: creation, the Exodus, the sun and moon standing still for Joshua, the fall of Rome, the wars of Arnon; Rabbi Akiva’s events follow as 5 to 9. The same numbering: splitting of the sea (5), the plague of the firstborn (6), the giving of the Torah (7), Jerusalem (8), the Temple (9). Each attribute refers to a different event than in the first exposition. -/
namespace Talmud.YoursOLordIsTheGreatness
open Catalog

def paragraph16 : List String := ["אמר", "הואיל", "ואתעביד", "לי", "ניסא", "בהאי", "קרא", "דרשינא", "ליה", "לך", "ה'", "הגדולה", "זו", "מעשה", "בראשית", "וכן", "הוא", "אומר", "(איוב", "ט,", "י)", "עושה", "גדולות", "עד", "אין", "חקר", "והגבורה", "זו", "יציאת", "מצרים", "שנאמר", "(שמות", "יד,", "לא)", "וירא", "ישראל", "את", "היד", "הגדולה", "וגו'", "והתפארת", "זו", "חמה", "ולבנה", "שיעמדו", "לו", "ליהושע", "שנאמר", "(יהושע", "י,", "יג)", "וידום", "השמש", "וירח", "עמד", "וגו'", "והנצח", "זו", "מפלתה", "של", "רומי", "וכן", "הוא", "אומר", "(ישעיהו", "סג,", "ג)", "ויז", "נצחם", "על", "בגדי", "וגו'", "וההוד", "זו", "מלחמת", "נחלי", "ארנון", "שנאמר", "(במדבר", "כא,", "יד)", "על", "כן", "יאמר", "בספר", "מלחמות", "ה'", "את", "והב", "בסופה", "וגו'", "כי", "כל", "בשמים", "ובארץ", "זו", "מלחמת", "סיסרא", "שנאמר", "(שופטים", "ה,", "כ)", "מן", "שמים", "נלחמו", "הכוכבים", "ממסלותם", "וגו'", "לך", "ה'", "הממלכה", "זו", "מלחמת", "עמלק", "וכן", "הוא", "אומר", "(שמות", "יז,", "טז)", "כי", "יד", "על", "כס", "יה", "והמתנשא", "זו", "מלחמת", "גוג", "ומגוג", "וכן", "הוא", "אומר", "(יחזקאל", "לח,", "ג)", "הנני", "אליך", "גוג", "נשיא", "ראש", "משך", "ותובל", "לכל", "לראש", "אמר", "רב", "חנן", "בר", "רבא", "אמר", "ר'", "יוחנן", "אפילו", "ריש", "גרגיתא", "מן", "שמיא", "מנו", "ליה"]
def paragraph17 : List String := ["במתניתא", "תנא", "משמיה", "דרבי", "עקיבא", "לך", "ה'", "הגדולה", "זו", "קריעת", "ים", "סוף", "והגבורה", "זו", "מכת", "בכורות", "והתפארת", "זו", "מתן", "תורה", "והנצח", "זו", "ירושלים", "וההוד", "זו", "בית", "המקדש:"]

def words : List String := paragraph16 ++ paragraph17
abbrev refersTo (akivaView : Bool) (attr : Nat) : Nat := if akivaView then 5 + attr else attr

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 42).take 5 = ["חמה", "ולבנה", "שיעמדו", "לו", "ליהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 162).take 3 = ["משמיה", "דרבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 40).take 4 = ["והתפארת", "זו", "חמה", "ולבנה"]) ∧
    (refersTo false 0 = 0 ∧ refersTo false 2 = 2 ∧ refersTo false 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Nat) :
    (inPassage «joshua» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 168).take 8 = ["זו", "קריעת", "ים", "סוף", "והגבורה", "זו", "מכת", "בכורות"]) ∧
    (refersTo true 0 = 5 ∧ refersTo true 2 = 7 ∧ refersTo true a ≠ refersTo false a) := by
  refine ⟨by decide, ?_⟩
  simp [refersTo] <;> omega

end Talmud.YoursOLordIsTheGreatness
