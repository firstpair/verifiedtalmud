import VerifiedTalmud.Catalog
/-! 7a:7–9, 7a:10, 7a:11–12, 7a:13–14, 7a:15. Test the distinction supplied by the later verse. For an ordinary person the act suffices, while for this priest the separate error in ruling is also needed. This explains the exclusion without using the aside to establish that premise. Take the two stated combinations as triggers, without classifying mixed cases. Neither trigger applies exactly when the ruling and the act have different settings. When ruling and action coincide, following the stated pattern for the ruler makes bringing one’s own offering and joining the public complementary. Record the shared ordinary case established by the verse. On the Day of Atonement the ruler still joins and the priest does not, so similarity of status alone would miss the distinction. Rav Pappa requires two qualified sources of rulings. In either asymmetric case precisely one ruling can count, precluding a comparison between two operative rulings. -/
namespace Talmud.RulingAlongsideTheCourt
open Catalog

set_option maxRecDepth 4096

def paragraph7 : List String := ["אמר", "מר", "משיח", "בפר", "ואין", "מביא", "אשם", "תלוי", "מנא", "ליה", "דאין", "מביא", "אשם", "תלוי"]
def paragraph8 : List String := ["דכתיב", "(ויקרא", "ה,", "יח)", "וכפר", "עליו", "הכהן", "על", "שגגתו", "אשר", "שגג", "מי", "שחטאתו", "ושגגתו", "שוה", "יצא", "משיח", "שאין", "שגגתו", "וחטאתו", "שוה", "דכתיב", "לאשמת", "העם", "הרי", "הוא", "משיח", "כצבור"]
def paragraph9 : List String := ["לאשמת", "העם", "ע\"כ", "לא", "קאמר", "ליה", "אלא", "אשם", "כדי", "נסבה:"]
def paragraph10 : List String := ["מתני׳", "הורה", "בפני", "עצמו", "ועשה", "בפני", "עצמו", "מתכפר", "לו", "בפני", "עצמו", "הורה", "עם", "הצבור", "ועשה", "עם", "הצבור", "מתכפר", "לו", "עם", "הצבור", "שאין", "ב\"ד", "חייבין", "עד", "שיורו", "לבטל", "מקצת", "ולקיים", "מקצת", "וכן", "המשיח", "ולא", "בעבודת", "כוכבים", "עד", "שיורו", "לבטל", "מקצת", "ולקיים", "מקצת:"]
def paragraph11 : List String := ["גמ׳", "מנהני", "מילי", "דת\"ר", "הורה", "עם", "הצבור", "ועשה", "עם", "הצבור", "יכול", "יביא", "פר", "לעצמו"]
def paragraph12 : List String := ["ודין", "הוא", "נשיא", "מוצא", "מכלל", "יחיד", "ומשיח", "מוצא", "מכלל", "יחיד", "מה", "נשיא", "חטא", "בפני", "עצמו", "מביא", "בפני", "עצמו", "חטא", "עם", "הצבור", "מתכפר", "לו", "עם", "הצבור", "אף", "משיח", "חטא", "בפני", "עצמו", "מביא", "בפני", "עצמו", "חטא", "עם", "הצבור", "מתכפר", "לו", "עם", "הצבור"]
def paragraph13 : List String := ["לא", "אם", "אמרת", "בנשיא", "שכן", "מתכפר", "לו", "עם", "הצבור", "ביום", "הכפורים", "תאמר", "במשיח", "שאין", "מתכפר", "לו", "עם", "הצבור", "ביום", "הכפורים"]
def paragraph14 : List String := ["הואיל", "ואין", "מתכפר", "לו", "עם", "הצבור", "ביום", "הכפורים", "יכול", "יביא", "פר", "לעצמו", "ת\"ל", "על", "חטאתו", "אשר", "חטא", "הא", "כיצד", "חטא", "בפני", "עצמו", "מביא", "בפני", "עצמו", "חטא", "עם", "הצבור", "מתכפר", "לו", "עם", "הצבור"]
def paragraph15 : List String := ["היכי", "דמי", "אילימא", "דהוא", "מופלא", "והם", "אינן", "מופלאין", "פשיטא", "דמתכפר", "לו", "בפני", "עצמו", "הוראה", "דלהון", "ולא", "כלום", "ובעי", "אתויי", "כשבה", "או", "שעירה", "כל", "חד", "וחד", "ואי", "דאינון", "מופלאין", "והוא", "לאו", "מופלא", "אמאי", "מתכפר", "לו", "בפני", "עצמו", "הא", "הוראה", "דידיה", "ולא", "כלום", "היא"]
def context7bp1 : List String := ["אמר", "רב", "פפא", "כגון", "שהיו", "מופלין", "שניהן"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def qualifies (priest ruling act : Bool) := act && (!priest || ruling)
def joins (ownRuling ownAct : Bool) := !ownRuling && !ownAct
def separateBull (ownRuling ownAct : Bool) := ownRuling && ownAct
def festivalGroup (priest : Bool) := !priest
def liveQuestion (priestExpert courtExpert : Bool) := priestExpert && courtExpert

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context7bp1.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem unequal (r a : Bool) :
    ((words.drop 4).take 4 = ["ואין", "מביא", "אשם", "תלוי"] ∧
     (words.drop 25).take 4 = ["מי", "שחטאתו", "ושגגתו", "שוה"] ∧
     (words.drop 49).take 3 = ["אשם", "כדי", "נסבה:"]) ∧
    (qualifies false r a ≠ qualifies true r a ↔ a = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem paired (r a : Bool) :
    ((words.drop 53).take 10 = ["הורה", "בפני", "עצמו", "ועשה", "בפני", "עצמו", "מתכפר", "לו", "בפני", "עצמו"] ∧
     (words.drop 63).take 10 = ["הורה", "עם", "הצבור", "ועשה", "עם", "הצבור", "מתכפר", "לו", "עם", "הצבור"]) ∧
    ((joins r a = false ∧ separateBull r a = false) ↔ r ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem comparison (p : Bool) :
    ((words.drop 103).take 4 = ["יכול", "יביא", "פר", "לעצמו"] ∧
     (words.drop 117).take 8 = ["מה", "נשיא", "חטא", "בפני", "עצמו", "מביא", "בפני", "עצמו"] ∧
     (words.drop 132).take 8 = ["אף", "משיח", "חטא", "בפני", "עצמו", "מביא", "בפני", "עצמו"]) ∧
    (separateBull p p = !(joins p p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem exception (p : Bool) :
    ((words.drop 160).take 7 = ["שאין", "מתכפר", "לו", "עם", "הצבור", "ביום", "הכפורים"] ∧
     (words.drop 179).take 5 = ["ת\"ל", "על", "חטאתו", "אשר", "חטא"] ∧
     (words.drop 192).take 7 = ["חטא", "עם", "הצבור", "מתכפר", "לו", "עם", "הצבור"]) ∧
    (festivalGroup p ≠ joins false false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem expertise (p c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context7bp1.drop 3).take 4 = ["כגון", "שהיו", "מופלין", "שניהן"] ∧
     (words.drop 202).take 5 = ["דהוא", "מופלא", "והם", "אינן", "מופלאין"] ∧
     (words.drop 224).take 6 = ["ואי", "דאינון", "מופלאין", "והוא", "לאו", "מופלא"]) ∧
    ((p ≠ c) ↔ ((p || c) = true ∧ liveQuestion p c = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.RulingAlongsideTheCourt
