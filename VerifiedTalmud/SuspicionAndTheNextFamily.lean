import VerifiedTalmud.Catalog
/-! 26a:1, 26a:2–3, 26a:7, 26a:10–12, 26a:13, 26a:14, 26a:17–19, 26a:20, 26a:24. Rav Ashi compares a marriage already made in another case of suspicion. In the absence of further grounds neither application of the analogy compels separation. Record the death of an existing wife, an intervening marriage that ended, and the expressly permitted relatives. Rav Hillel raises divorce of the existing wife separately. Use a flag for death rather than divorce. Alternation avoids the two like events that would raise the presumption attributed to Rabbi Yehuda HaNasi. Model the two explanations as independent ways to remove a suspected opportunity, infrequent visits or active caution. They are arguments within the passage. Encode deference of the suspected man to his father, but no parallel presumption for his son. Permission extends even to the less obvious son. The closing formula repeats three words from 17a. The qualification that the brothers did not live at the same time comes immediately after those words. For the second case label the two prohibited close relationships by matching indices. Each opposite pair is available. A lesser prohibition in the first case still calls for release. The dispute reported by Rabbi Eliezer concerns unions already made. For the initial restriction, the alternative explanation fears loss of the second opportunity even without attachment. Two brothers have died and one acts. The answer on the next page entertains losing one more brother but does not assume the death of two. Count those still available after the first act. -/
namespace Talmud.SuspicionAndTheNextFamily
open Catalog

def paragraph1 : List String := ["ברננה", "לא", "מפקינן", "ה\"נ", "ברננה", "לא", "מפקינן:"]
def paragraph2 : List String := ["מתני׳", "וכולם", "שהיו", "להם", "נשים", "ומתו", "מותרות", "לינשא", "להם"]
def paragraph3 : List String := ["וכולן", "שנישאו", "לאחרים", "ונתגרשו", "או", "שנתאלמנו", "מותרות", "לינשא", "להם", "וכולן", "מותרות", "לבניהם", "או", "לאחיהם:"]
def paragraph7 : List String := ["וכולן", "שנישאו", "וכו':", "קס\"ד", "מיתה", "אמיתה", "וגירושין", "אגירושין"]
def paragraph10 : List String := ["וכולן", "מותרות", "לבניהם", "או", "לאחיהם:", "מאי", "שנא", "מהא", "דתנן", "הנטען", "מן", "האשה", "אסור", "באמה", "ובבתה", "ובאחותה"]
def paragraph11 : List String := ["נשי", "לגבי", "נשי", "שכיחן", "דאזלן", "גברי", "לגבי", "גברי", "לא", "שכיחן"]
def paragraph12 : List String := ["אי", "נמי", "נשי", "דלא", "אסרן", "שכיבתן", "אהדדי", "לא", "קפדי", "אהדדי", "גברי", "דאסרן", "שכיבתן", "אהדדי", "קפדי", "אהדדי"]
def paragraph13 : List String := ["אי", "הכי", "אביו", "נמי", "לא", "מיבעיא", "קאמר", "לא", "מיבעי'", "אביו", "דבזיז", "בניה", "מיניה", "אבל", "בנו", "דלא", "בזיז", "אביו", "מיניה", "אימא", "לא", "קמ\"ל:"]
def paragraph14 : List String := ["הדרן", "עלך", "כיצד", "אשת", "אחיו"]
def paragraph17 : List String := ["איסור", "מצוה", "ואיסור", "קדושה", "חולצת", "ולא", "מתייבמת"]
def paragraph18 : List String := ["היתה", "אחת", "מהן", "אסורה", "על", "זה", "איסור", "ערוה", "והשניה", "אסורה", "על", "זה", "איסור", "ערוה", "האסורה", "לזה", "מותרת", "לזה", "והאסורה", "לזה", "מותרת", "לזה"]
def paragraph19 : List String := ["וזו", "היא", "שאמרו", "אחותה", "כשהיא", "יבמתה", "או", "חולצת", "או", "מתייבמת:"]
def paragraph20 : List String := ["גמ׳", "ש\"מ", "יש", "זיקה", "דאי", "אין", "זיקה", "מכדי", "הני", "מתרי", "בתי", "קאתיין", "האי", "לייבם", "חדא", "והאי", "לייבם", "חדא"]
def paragraph24 : List String := ["אי", "הכי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph24
def context25bp14 : List String := ["אמרו", "ליה", "רבנן", "לרב", "אשי", "גמרא", "או", "סברא", "אמר", "להו", "מתני׳", "היא", "הנטען", "משפחה", "ונשתחררה", "מעובדת", "כוכבים", "ונתגיירה", "הרי", "זה", "לא", "יכנוס", "ואם", "כנס", "אין", "מוציא", "אלמא"]
def context26ap5 : List String := ["אמר", "ליה", "רב", "הלל", "לרב", "אשי", "והתניא", "אפי'", "נתגרשו", "לא", "קשיא", "הא", "דהואי", "קטטה", "הא", "דלא", "הואי", "קטטה"]
def context26ap8 : List String := ["נימא", "מתניתין", "דלא", "כרבי", "דאי", "כרבי", "האמר", "בתרי", "זימני", "הויא", "חזקה"]
def context26ap15 : List String := ["מתני׳", "ארבעה", "אחין", "שנים", "מהם", "נשואים", "שתי", "אחיות", "ומתו", "הנשואים", "את", "האחיות", "הרי", "אלו", "חולצות", "ולא", "מתייבמות", "ואם", "קדמו", "וכנסו", "יוציאו", "רבי", "אליעזר", "אומר", "ב\"ש", "אומרים", "יקיים", "וב\"ה", "אומרי'", "יוציאו"]
def context26ap9 : List String := ["לא", "מיתה", "אגירושין", "וגירושין", "אמיתה:"]
def context17ap11 : List String := ["מתני׳", "כיצד", "אשת", "אחיו", "שלא", "היה", "בעולמו", "שני", "אחים", "ומת", "אחד", "מהן", "ונולד", "להן", "אח", "ואח\"כ", "ייבם", "השני", "את", "אשת", "אחיו", "ומת", "הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "והשניה", "משום", "צרתה"]
def context26ap21 : List String := ["לעולם", "אימא", "לך", "אין", "זיקה", "ומשום", "דקסבר", "אסור", "לבטל", "מצות", "יבמין", "דלמא", "אדמייבם", "חד", "מיית", "אידך", "וקמבטל", "מצות", "יבמין"]
def context26ap23 : List String := ["לא", "מיבעיא", "קאמרינן", "לא", "מיבעיא", "תלתא", "דודאי", "בטלה", "מצות", "יבמין", "אבל", "ד'", "למיתה", "לא", "חיישינן", "קמ\"ל"]
def context26bp1 : List String := ["חמשה", "נמי", "למיתה", "דתרי", "לא", "חיישינן"]
def permit (widowed intervening relative : Bool) := widowed || intervening || relative
def suspect (visits careless : Bool) := visits && careless
def cross (brother sister : Bool) := brother != sister
def endangered (brothers : Nat) := decide (brothers - 3 ≤ 1)
def chapter : List String := ["כיצד","אשת","אחיו"]
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context25bp14.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rav-hillel» then decide ((context26ap5.drop 0).take 4 = ["אמר", "ליה", "רב", "הלל"]) else
  if p = «rabi» then decide ((context26ap8.drop 2).take 2 = ["דלא", "כרבי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context26ap15.drop 21).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem rumor (rumor : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["ברננה", "לא", "מפקינן"]) ∧
    ((rumor && false) = false) := by
  refine ⟨by decide, ?_⟩
  cases rumor <;> decide

theorem changes (w m r : Bool) :
    (inPassage «rav-hillel» = true ∧
     (words.drop 9).take 4 = ["שהיו", "להם", "נשים", "ומתו"] ∧
     (words.drop 17).take 5 = ["שנישאו", "לאחרים", "ונתגרשו", "או", "שנתאלמנו"] ∧
     (words.drop 26).take 4 = ["מותרות", "לבניהם", "או", "לאחיהם:"]) ∧
    (permit true m r = true ∧ permit w true r = true ∧ permit w m true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> cases r <;> decide

theorem alternation (first : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 5 = ["קס\"ד", "מיתה", "אמיתה", "וגירושין", "אגירושין"]) ∧
    (((context26ap9.drop 1).take 4 = ["מיתה", "אגירושין", "וגירושין", "אמיתה:"]) ∧ ((first == !first) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem routes (c v : Bool) :
    ((words.drop 47).take 7 = ["הנטען", "מן", "האשה", "אסור", "באמה", "ובבתה", "ובאחותה"] ∧
     (words.drop 59).take 5 = ["גברי", "לגבי", "גברי", "לא", "שכיחן"] ∧
     (words.drop 74).take 6 = ["גברי", "דאסרן", "שכיבתן", "אהדדי", "קפדי", "אהדדי"]) ∧
    (suspect false c = false ∧ suspect v false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem father  :
    ((words.drop 89).take 4 = ["אביו", "דבזיז", "בניה", "מיניה"] ∧
     (words.drop 93).take 6 = ["אבל", "בנו", "דלא", "בזיז", "אביו", "מיניה"]) ∧
    ([(true,permit false false true),(false,permit false false true)] = [(true,true),(false,true)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem closingTitle  :
    ((words.drop 102).take 5 = ["הדרן", "עלך", "כיצד", "אשת", "אחיו"]) ∧
    (((context17ap11.drop 1).take 6 = ["כיצד", "אשת", "אחיו", "שלא", "היה", "בעולמו"]) ∧ ((["כיצד","אשת","אחיו","שלא","היה","בעולמו"] : List String).take 3 = chapter ∧ chapter.length = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem diagonal (b : Bool) :
    ((words.drop 107).take 7 = ["איסור", "מצוה", "ואיסור", "קדושה", "חולצת", "ולא", "מתייבמת"] ∧
     (words.drop 128).take 4 = ["האסורה", "לזה", "מותרת", "לזה"] ∧
     (words.drop 142).take 4 = ["או", "חולצת", "או", "מתייבמת:"]) ∧
    (cross b b = false ∧ cross b (!b) = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem inference (attachment : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 147).take 3 = ["ש\"מ", "יש", "זיקה"] ∧
     (words.drop 158).take 6 = ["האי", "לייבם", "חדא", "והאי", "לייבם", "חדא"]) ∧
    (((context26ap21.drop 7).take 4 = ["אסור", "לבטל", "מצות", "יבמין"]) ∧ ((attachment || endangered 4) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases attachment <;> decide

theorem five (n : Nat) :
    ((words.drop 164).take 2 = ["אי", "הכי"]) ∧
    (((context26ap23.drop 10).take 5 = ["אבל", "ד'", "למיתה", "לא", "חיישינן"] ∧ (context26bp1.drop 0).take 6 = ["חמשה", "נמי", "למיתה", "דתרי", "לא", "חיישינן"]) ∧ (endangered (n+3) = true ↔ n ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [endangered]

end Talmud.SuspicionAndTheNextFamily
