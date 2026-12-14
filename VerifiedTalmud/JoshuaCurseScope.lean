import VerifiedTalmud.Catalog
/-! 113a:11–13. The first flag marks rebuilding Jericho under another name, the second another city under the name Jericho. The flags record dew and rain falling. The oath in the verse excludes both. -/
namespace Talmud.JoshuaCurseScope
open Catalog

def paragraph11 : List String := ["אחאב", "שושביניה", "הוה", "אתא", "איהו", "ואליהו", "למשאל", "בשלמא", "בי", "טמיא", "יתיב", "וקאמר", "דילמא", "כי", "מילט", "יהושע", "הכי", "לט", "לא", "יריחו", "על", "שם", "עיר", "אחרת", "ולא", "עיר", "אחרת", "על", "שם", "יריחו", "א\"ל", "אליהו", "אין", "אמר", "ליה", "השתא", "לווטתא", "דמשה", "לא", "קא", "מקיימא", "דכתיב", "(דברים", "יא,", "טז)", "וסרתם", "ועבדתם", "וגו'", "וכתיב", "וחרה", "אף", "ה'", "בכם", "ועצר", "את", "השמים", "וגו'", "וההוא", "גברא", "אוקים", "ליה", "עבודת", "כוכבים", "על", "כל", "תלם", "ותלם", "ולא", "שביק", "ליה", "מיטרא", "דמיזל", "מיסגד", "ליה", "לווטתא", "דיהושע", "תלמידיה", "מקיימא"]
def paragraph12 : List String := ["מיד", "(מלכים", "א", "יז,", "יג)", "ויאמר", "אליהו", "התשבי", "מתושבי", "גלעד", "חי", "ה'", "אלהי", "ישראל", "אם", "יהיה", "טל", "ומטר", "וגו'", "בעי", "רחמי", "והבו", "ליה", "אקלידא", "דמטרא", "וקם", "ואזל"]
def paragraph13 : List String := ["(מלכים", "א", "יז,", "ב)", "ויהי", "דבר", "ה'", "אליו", "לאמר", "לך", "מזה", "ופנית", "לך", "קדמה", "ונסתרת", "בנחל", "כרית", "(מלכים", "א", "יז,", "ו)", "והעורבים", "מביאים", "לו", "לחם", "ובשר", "בבקר", "וגו'", "מהיכא", "אמר", "רב", "יהודה", "אמר", "רב", "מבי", "טבחי", "דאחאב", "(מלכים", "א", "יז,", "ז)", "ויהי", "מקץ", "ימים", "וייבש", "הנחל", "כי", "לא", "היה", "גשם", "בארץ", "כיון", "דחזא", "דאיכא", "צערא", "בעלמא", "כתיב", "(מלכים", "א", "יז,", "ב)", "ויהי", "דבר", "ה'", "אליו", "לאמר", "קום", "לך", "צרפתה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev cursed (jericho otherName : Bool) := jericho || otherName
abbrev withheld (dew rain : Bool) := !dew && !rain

def inPassage (p : Person) : Bool :=
  if p = «ahab» then decide ((words.drop 0).take 1 = ["אחאב"]) else
  if p = «elijah» then decide ((words.drop 31).take 1 = ["אליהו"]) else
  if p = «joshua» then decide ((words.drop 15).take 1 = ["יהושע"]) else
  if p = «moses» then decide ((words.drop 37).take 1 = ["דמשה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 135).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 137).take 3 = ["אמר", "רב", "מבי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «ahab» = true ∧
     inPassage «elijah» = true ∧
     inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 12 = ["לא", "יריחו", "על", "שם", "עיר", "אחרת", "ולא", "עיר", "אחרת", "על", "שם", "יריחו"]) ∧
    (cursed a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d r : Bool) :
    (inPassage «ahab» = true ∧
     inPassage «elijah» = true ∧
     inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 92).take 4 = ["אם", "יהיה", "טל", "ומטר"]) ∧
    (withheld d r = true ↔ d = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.JoshuaCurseScope
