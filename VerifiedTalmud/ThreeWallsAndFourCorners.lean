import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:1, 38a:2–3, 38a:4–5, 38a:6–7, 38a:13, 38a:16. Reserve one unit for the command and one for roofing. Of the remaining three walls, tradition reduces the third to a handbreadth. Compare the resulting length with three walls of the same positive width. Read the two quantities as fourteen and seventy days. Their arithmetic mean is forty-two. The comparison with menstruation selects the two-week reading in the reply. Use Bar Adda Mari’s explanation of the extra wording. Starting with four, allow up to three omissions. This is equivalent to requiring at least one placement on the outer altar. One analogy uses the outer location and the other the four corners of the sin offering. Within the four placements exactly the intermediate counts separate the two tests. Against the discussion by Rav Adda bar Yitzḥak and Rava compare one upper application with three additional lower ones. Once a positive application is above, the proposed no-mixing rule forces zero below. The objection takes the expression to locate a midpoint. Rava bar Sheila reads it as the exposed surface instead. A surface can be exposed without being the midpoint. -/
namespace Talmud.ThreeWallsAndFourCorners
open Catalog

def paragraph1 : List String := ["התם", "חד", "קרא", "כוליה", "לגופיה", "וחד", "לסככה", "אתאי", "הלכתא", "וגרעתה", "לשלישית", "ואוקימתה", "אטפח"]
def paragraph2 : List String := ["אלא", "מעתה", "(ויקרא", "יב,", "ה)", "וטמאה", "שבועים", "שבעים", "אהני", "קרא", "ואהני", "מסורת", "ארבעים", "ותרין", "בעיא", "למיתב"]
def paragraph3 : List String := ["שאני", "התם", "דכתי'", "(ויקרא", "יב,", "ה)", "כנדתה"]
def paragraph4 : List String := ["ותנא", "מייתי", "לה", "מהכא", "(ויקרא", "ד,", "כו)", "וכפר", "וכפר", "וכפר", "מפני", "הדין"]
def paragraph5 : List String := ["שיכול", "והלא", "דין", "הוא", "נאמרו", "דמים", "למטה", "ונאמרו", "דמים", "למעלה", "מה", "מתן", "דמים", "האמורים", "למטה", "שנתנן", "במתנה", "אחת", "כיפר", "אף", "דמים", "האמורים", "למעלה", "שנתנן", "במתנה", "אחת", "כיפר"]
def paragraph6 : List String := ["או", "כלך", "לדרך", "זו", "נאמרו", "דמים", "בפנים", "ונאמרו", "דמים", "בחוץ", "מה", "דמים", "האמורים", "בפנים", "חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "ולא", "כלום", "אף", "דמים", "האמורין", "בחוץ", "חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "ולא", "כלום"]
def paragraph7 : List String := ["נראה", "למי", "דומה", "דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מבפנים", "או", "כלך", "לדרך", "זו", "דנין", "חטאת", "וארבע", "קרנות", "מחטאת", "וארבע", "קרנות", "ואל", "יוכיח", "חוץ", "שאין", "חטאת", "וארבע", "קרנות"]
def paragraph13 : List String := ["אימא", "וכפר", "אע\"פ", "שלא", "נתן", "אלא", "אחת", "למעלה", "ושלש", "למטה"]
def paragraph16 : List String := ["הזה", "על", "טהרו", "של", "מזבח", "שבע", "פעמים"]
def context38ap9 : List String := ["והאי", "מיבעי", "ליה", "לגופיה", "אמר", "רבא", "בר", "אדא", "מרי", "אסברה", "לי", "אמר", "קרא", "וכפר", "ונסלח", "זו", "היא", "כפרה", "זו", "היא", "סליחה"]
def context38ap12 : List String := ["אמר", "רבא", "איזהו", "דבר", "שצריך", "שלש", "הוי", "אומר", "אלו", "קרנות"]
def context38ap11 : List String := ["אמר", "רב", "אדא", "בר", "יצחק", "א\"כ", "ביטלת", "תורת", "ארבע", "קרנות", "ואי", "רחמנא", "אמר", "ליבטלון"]
def context38bp1 : List String := ["מאי", "לאו", "אפלגיה", "דמזבח", "כדאמרי", "אינשי", "טהר", "טיהרא", "דיומא", "אמר", "רבא", "בר", "שילא", "לא", "אגילוייה", "דכתיב", "(שמות", "כד,", "י)", "וכעצם", "השמים", "לטוהר"]
def context37bp16 : List String := ["אלא", "מעתה", "(ויקרא", "כג,", "מב)", "בסכת", "בסכת", "בסוכות", "אהני", "מקרא", "ואהני", "מסורת", "חמשא", "דפנתא", "בעי", "למיעבד"]
def context38ap8 : List String := ["תלמוד", "לומר", "וכפר", "וכפר", "וכפר", "(מפני", "הדין)", "וכפר", "אע\"פ", "שלא", "נתן", "אלא", "שלש", "וכפר", "אע\"פ", "שלא", "נתן", "אלא", "שתים", "וכפר", "אע\"פ", "שלא", "נתן", "אלא", "אחת"]
def context38ap14 : List String := ["לא", "מצינו", "דמים", "שחציין", "למעלה", "וחציין", "למטה", "ולא", "והתנן", "הזה", "ממנו", "אחת", "למעלה", "ושבע", "למטה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph13 ++ paragraph16

def outer (n : Nat) := decide (0 < n)
def inner (n : Nat) := decide (4 ≤ n)

def inPassage (p : Person) : Bool :=
  if p = «bar-adda-mari» then decide ((context38ap9.drop 6).take 3 = ["בר", "אדא", "מרי"]) else
  if p = «rava» then decide ((context38ap12.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-adda-bar-yitzhak» then decide ((context38ap11.drop 1).take 4 = ["רב", "אדא", "בר", "יצחק"]) else
  if p = «rava-b-sheila» then decide ((context38bp1.drop 10).take 3 = ["רבא", "בר", "שילא"]) else
  false

theorem deductionsForTheSukka (w : Nat) :
    ((context37bp16.drop 12).take 4 = ["חמשא", "דפנתא", "בעי", "למיעבד"] ∧
     (words.drop 1).take 6 = ["חד", "קרא", "כוליה", "לגופיה", "וחד", "לסככה"] ∧
     (words.drop 9).take 4 = ["וגרעתה", "לשלישית", "ואוקימתה", "אטפח"]) ∧
    (1 ≤ w → 5 - 1 - 1 = 3 ∧ (3*w - (2*w + 1) = w - 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem weeksOrSeventy (n : Nat) :
    ((words.drop 19).take 2 = ["שבועים", "שבעים"] ∧
     (words.drop 25).take 2 = ["ארבעים", "ותרין"] ∧
     (words.drop 35).take 1 = ["כנדתה"]) ∧
    ((2*n = 2*7 + 70 ↔ n = 42) ∧ 2*7 < 42) := by
  refine ⟨by decide, ?_⟩
  omega

theorem onePlacement (omitted : Nat) :
    (inPassage «bar-adda-mari» = true ∧
     (context38ap8.drop 19).take 6 = ["וכפר", "אע\"פ", "שלא", "נתן", "אלא", "אחת"] ∧
     (words.drop 43).take 3 = ["וכפר", "וכפר", "וכפר"] ∧
     (words.drop 63).take 4 = ["שנתנן", "במתנה", "אחת", "כיפר"]) ∧
    (omitted ≤ 4 → (outer (4-omitted) = true ↔ omitted ≤ 3)) := by
  refine ⟨by decide, ?_⟩
  simp [outer] <;> omega

theorem rivalAnalogies (n : Nat) :
    ((words.drop 89).take 8 = ["חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "ולא", "כלום"] ∧
     (words.drop 112).take 3 = ["דנין", "חוץ", "מחוץ"] ∧
     (words.drop 123).take 4 = ["דנין", "חטאת", "וארבע", "קרנות"]) ∧
    (n ≤ 4 → (outer n ≠ inner n ↔ 1 ≤ n ∧ n ≤ 3)) := by
  refine ⟨by decide, ?_⟩
  simp [outer, inner] <;> omega

theorem omittedOrBelow (high low : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-adda-bar-yitzhak» = true ∧
     (context38ap14.drop 0).take 7 = ["לא", "מצינו", "דמים", "שחציין", "למעלה", "וחציין", "למטה"] ∧
     (words.drop 143).take 4 = ["אחת", "למעלה", "ושלש", "למטה"]) ∧
    (0 < high → (¬(0 < high ∧ 0 < low) ↔ low = 0)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem surfaceOrMiddle (exposed middle : Bool) :
    (inPassage «rava-b-sheila» = true ∧
     (context38bp1.drop 13).take 2 = ["לא", "אגילוייה"] ∧
     (words.drop 148).take 6 = ["על", "טהרו", "של", "מזבח", "שבע", "פעמים"]) ∧
    ((exposed = true ∧ (exposed && middle) = false) ↔ exposed = true ∧ middle = false) := by
  refine ⟨by decide, ?_⟩
  cases exposed <;> cases middle <;> decide

end Talmud.ThreeWallsAndFourCorners
