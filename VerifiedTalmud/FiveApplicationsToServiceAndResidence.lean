import VerifiedTalmud.Catalog
/-! 3b:1–2, 3b:3, 3b:4–6, 3b:7–9, 3b:10–12, 3b:13–14, 3b:17. For the geographical cases, a demand to ascend can stand but the escaped slave cannot be forced back abroad. The alternative version concerns the quality of the home. Test both difficult cases. Ascent may be required despite a worse home, and departure cannot be compelled even for a better one. Model the priest on duty and the daytime traveler while traveling by the same time flag. In each example the obligation resumes outside the stated activity. The clothing permission invoked in the proposed exemption is limited to service. Its failure off duty defeats the blanket inference. Given a suitable place on the head, the separate restriction on an intervening object under the priestly garment does not bar that mitzva. The report of visible hair between the plate and the turban supplies the space assumed in the previous comparison. The response continues on 4a. The apparent exclusion concerns land, while the discussion retains other forms of release. A missing land condition is insufficient to infer total nonparticipation. -/
namespace Talmud.FiveApplicationsToServiceAndResidence
open Catalog

set_option maxRecDepth 4096

def paragraph1 : List String := ["לאתויי", "עבדים", "ולמאן", "דתני", "עבדים", "בהדיא", "לאתויי", "מאי", "לאתויי", "מנוה", "היפה", "לנוה", "הרעה"]
def paragraph2 : List String := ["ואין", "הכל", "מוציאין", "לאתויי", "עבד", "שברח", "מח\"ל", "לארץ:"]
def paragraph3 : List String := ["הכל", "מעלין", "לירושלים", "לאתויי", "מנוה", "היפה", "לנוה", "הרעה", "ואין", "הכל", "מוציאין", "לאתויי", "מאי", "לאתויי", "מנוה", "הרעה", "לנוה", "היפה:"]
def paragraph4 : List String := ["הכל", "חייבין", "בסוכה", "כהנים", "לוים", "וישראלים", "פשיטא", "אי", "הני", "לא", "מחייבי", "מאן", "מיחייבי"]
def paragraph5 : List String := ["כהנים", "איצטריכא", "ליה", "סד\"א", "הואיל", "וכתיב", "(ויקרא", "כג,", "מב)", "בסוכות", "תשבו", "ואמר", "מר", "תשבו", "שבעת", "ימים", "כעין", "תדורו", "מה", "דירה", "איש", "ואשתו", "אף", "סוכה", "איש", "ואשתו", "והני", "כהנים", "הואיל", "ובני", "עבודה", "נינהו", "לא", "ליחייבו"]
def paragraph6 : List String := ["קא", "משמע", "לן", "נהי", "דפטירי", "בשעת", "עבודה", "בלא", "שעת", "עבודה", "חיובי", "מיחייבי", "מידי", "דהוה", "אהולכי", "דרכים", "דאמר", "מר", "הולכי", "דרכים", "ביום", "פטורין", "מן", "הסוכה", "ביום", "וחייבים", "בלילה:"]
def paragraph7 : List String := ["הכל", "חייבין", "בציצית", "כהנים", "לוים", "וישראלים", "פשיטא"]
def paragraph8 : List String := ["כהנים", "איצטריך", "ליה", "סד\"א", "הואיל", "וכתיב", "(דברים", "כב,", "יא)", "לא", "תלבש", "שעטנז", "גדילים", "תעשה", "לך", "מאן", "דלא", "אישתרי", "כלאים", "לגביה", "בלבישה", "הוא", "דמחייב", "במצות", "ציצית", "והני", "כהנים", "הואיל", "ואשתרי", "כלאים", "לגבייהו", "לא", "לחייבו"]
def paragraph9 : List String := ["קמ\"ל", "נהי", "דאישתרי", "בעידן", "עבודה", "בלא", "עידן", "עבודה", "לא", "אישתרי:"]
def paragraph10 : List String := ["הכל", "חייבין", "בתפילין", "כהנים", "לוים", "וישראלים", "פשיטא", "כהנים", "איצטריך", "ליה", "סד\"א", "הואיל", "וכתיב", "(דברים", "ו,", "ח)", "וקשרתם", "לאות", "על", "ידך", "והיו", "לטוטפות", "בין", "עינך", "כל", "דאיתיה", "במצוה", "דיד", "איתיה", "במצוה", "דראש"]
def paragraph11 : List String := ["והני", "כהנים", "הואיל", "וליתנהו", "במצוה", "דיד", "דכתיב", "(ויקרא", "ו,", "ג)", "ילבש", "על", "בשרו", "שלא", "יהא", "דבר", "חוצץ", "בינו", "ובין", "בשרו", "אימא", "במצוה", "דראש", "נמי", "לא", "ליחייבו"]
def paragraph12 : List String := ["קמ\"ל", "דלא", "מעכבי", "אהדדי", "כדתנן", "תפלה", "של", "יד", "אינה", "מעכבת", "של", "ראש", "ושל", "ראש", "אינה", "מעכבת", "של", "יד"]
def paragraph13 : List String := ["ומאי", "שנא", "דיד", "דכתיב", "ילבש", "על", "בשרו", "ראש", "נמי", "כתיב", "(שמות", "כט,", "ו)", "ושמת", "המצנפת", "על", "ראשו"]
def paragraph14 : List String := ["תנא", "שערו", "היה", "נראה", "בין", "ציץ", "למצנפת", "ששם", "מניח", "תפילין"]
def paragraph17 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "ותנן", "שוה", "היובל", "לראש", "השנה", "לתקיעה", "ולברכות", "דאיתיה", "במצות", "יובל", "איתיה", "במצות", "ראש", "השנה", "דליתיה", "במצות", "יובל", "ליתיה", "במצות", "ר\"ה", "והני", "כהני", "הואיל", "וליתנהו", "במצות", "דיובל", "דתנן", "כהנים", "ולוים", "מוכרין", "לעולם"]
def context3ap17 : List String := ["הכל", "מעלין", "לא\"י", "לאתויי", "מאי"]
def context3bp15 : List String := ["הכל", "חייבין", "בתקיעת", "שופר", "כהנים", "לוים", "וישראלים", "פשיטא", "כהנים", "איצטריכא", "ליה", "סד\"א", "הואיל", "וכתיב", "(במדבר", "כט,", "א)", "יום", "תרועה", "יהיה", "לכם", "מאן", "דליתיה", "אלא", "בתקיעה", "דחד", "יומא", "חייב"]
def context4ap1 : List String := ["וגואלין", "לעולם", "אימא", "במצות", "ר\"ה", "נמי", "לא", "ליחייבו", "קמשמע", "לן", "נהי", "דליתנהו", "בהשמטת", "קרקע", "בהשמטת", "כספים", "בשילוח", "עבדים", "מיהא", "איתנהו:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph17

def compelMove (entering _improves : Bool) := entering
def booth (busy : Bool) := !busy
def priestlyMixture (atWork : Bool) := atWork
def validHead (space _arm : Bool) := space
def participates (land debt servants : Bool) := land || debt || servants

theorem ascent (better : Bool) :
    ((context3ap17.drop 0).take 3 = ["הכל", "מעלין", "לא\"י"] ∧
     (words.drop 0).take 2 = ["לאתויי", "עבדים"] ∧
     (words.drop 16).take 5 = ["לאתויי", "עבד", "שברח", "מח\"ל", "לארץ:"]) ∧
    (compelMove true better = true ∧ compelMove false better = false) := by
  refine ⟨by decide, ?_⟩
  cases better <;> decide

theorem jerusalem :
    ((words.drop 21).take 3 = ["הכל", "מעלין", "לירושלים"] ∧
     (words.drop 34).take 5 = ["לאתויי", "מנוה", "הרעה", "לנוה", "היפה:"]) ∧
    (compelMove true false = true ∧ compelMove false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem boothDuty (active : Bool) :
    ((words.drop 39).take 3 = ["הכל", "חייבין", "בסוכה"] ∧
     (words.drop 81).take 3 = ["ובני", "עבודה", "נינהו"] ∧
     (words.drop 89).take 9 = ["נהי", "דפטירי", "בשעת", "עבודה", "בלא", "שעת", "עבודה", "חיובי", "מיחייבי"]) ∧
    (booth active = true ↔ active = false) := by
  refine ⟨by decide, ?_⟩
  cases active <;> decide

theorem fringes (onDuty : Bool) :
    ((words.drop 113).take 3 = ["הכל", "חייבין", "בציצית"] ∧
     (words.drop 147).take 4 = ["הואיל", "ואשתרי", "כלאים", "לגבייהו"] ∧
     (words.drop 158).take 5 = ["בלא", "עידן", "עבודה", "לא", "אישתרי:"]) ∧
    (priestlyMixture onDuty = true ↔ onDuty = true) := by
  refine ⟨by decide, ?_⟩
  cases onDuty <;> decide

theorem independent (arm room : Bool) :
    ((words.drop 163).take 3 = ["הכל", "חייבין", "בתפילין"] ∧
     (words.drop 207).take 7 = ["שלא", "יהא", "דבר", "חוצץ", "בינו", "ובין", "בשרו"] ∧
     (words.drop 225).take 7 = ["תפלה", "של", "יד", "אינה", "מעכבת", "של", "ראש"]) ∧
    (validHead true arm = true ∧ validHead room true = validHead room false) := by
  refine ⟨by decide, ?_⟩
  cases arm <;> cases room <;> decide

theorem turban :
    ((words.drop 251).take 4 = ["ושמת", "המצנפת", "על", "ראשו"] ∧
     (words.drop 259).take 6 = ["בין", "ציץ", "למצנפת", "ששם", "מניח", "תפילין"]) ∧
    (validHead true false = true ∧ validHead false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem jubilee (land : Bool) :
    ((context3bp15.drop 0).take 4 = ["הכל", "חייבין", "בתקיעת", "שופר"] ∧
     (context4ap1.drop 10).take 10 = ["נהי", "דליתנהו", "בהשמטת", "קרקע", "בהשמטת", "כספים", "בשילוח", "עבדים", "מיהא", "איתנהו:"] ∧
     (words.drop 271).take 6 = ["שוה", "היובל", "לראש", "השנה", "לתקיעה", "ולברכות"] ∧
     (words.drop 297).take 4 = ["כהנים", "ולוים", "מוכרין", "לעולם"]) ∧
    (participates land true true = true ∧ participates false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

end Talmud.FiveApplicationsToServiceAndResidence
