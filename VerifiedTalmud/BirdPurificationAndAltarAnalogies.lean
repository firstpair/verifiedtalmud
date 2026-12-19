import VerifiedTalmud.Catalog
/-! 51a:1–3, 51a:4–10, 51a:11–12, 51a:13–16, 51a:17, 51a:19–21. For removal of carcass impurity compare slaughter and pinching of a bird found to be a tereifa. Rabbi Meir extends the rule, Rabbi Yosei limits it. The anonymous reply notes the nonsacred starting point, so this does not settle a chain entirely within sacred law. In order, record the overnight chain from meat through altar portions to blood, departure and the private altar, impurity, improper time and its effect, improper place by comparison, and disqualified officiants. The list concerns retention after ascent, not initial fitness. The objection contrasts disqualified cases with proper uses. With the inclusive verse as an independent ground, dropping the disputed inference need not remove the result. Use the outer altar and the first base encountered from the entrance. The repetitions exclude an inner destination, disclaim a base requirement for the inner altar itself and affirm a base for the burnt-offering altar. Rabbi Yishmael treats the atoning application as at least as demanding in this respect as the nonatoning remainder. Given the latter requirement, this transfer already forces a base for the initial application. Test the independence of the two cues. Identification of the external altar from the entrance survives removal of the base cue. That cue can still require a base for the burnt-offering altar, as the next side repeats. -/
namespace Talmud.BirdPurificationAndAltarAnalogies
open Catalog

def paragraph1 : List String := ["מטהרת", "טריפתה", "מטומאתה", "אף", "מליקה", "שמכשרתה", "באכילה", "תטהר", "טריפתה", "מטומאתה"]
def paragraph2 : List String := ["ר'", "יוסי", "אומר", "דיה", "כנבלת", "בהמה", "טהורה", "ששחיטתה", "מטהרתה", "ולא", "מליקתה"]
def paragraph3 : List String := ["ולא", "היא", "התם", "תיהוי", "היא", "משחיטה", "דחולין", "קאתיין."]
def paragraph4 : List String := ["דבר", "הלמד", "בבנין", "אב", "מהו", "שילמד", "בהיקש", "ובג\"ש", "ובק\"ו", "ובבנין", "אב"]
def paragraph5 : List String := ["פשוט", "מהא", "חדא", "מפני", "מה", "אמרו", "לן", "בדם", "כשר", "שהרי", "לן", "באימורין", "כשר", "לן", "באימורין", "כשר", "שהרי", "לן", "בבשר", "כשר"]
def paragraph6 : List String := ["יוצא", "הואיל", "ויוצא", "כשר", "בבמה"]
def paragraph7 : List String := ["טמא", "הואיל", "והותר", "בעבודת", "ציבור"]
def paragraph8 : List String := ["חוץ", "לזמנו", "הואיל", "ומרצה", "לפיגולו"]
def paragraph9 : List String := ["חוץ", "למקומו", "הואיל", "והוקש", "לחוץ", "לזמנו"]
def paragraph10 : List String := ["שקיבלו", "פסולין", "וזרקו", "דמן", "בהנך", "פסולין", "דחזו", "לעבודת", "ציבור"]
def paragraph11 : List String := ["וכי", "דנין", "דבר", "שלא", "בהכשירו", "מדבר", "שבהכשירו"]
def paragraph12 : List String := ["תנא", "מזאת", "תורת", "העולה", "ריבה", "סמיך", "ליה:"]
def paragraph13 : List String := ["שירי", "הדם", "כו':", "מאי", "טעמא", "אמר", "קרא", "(ויקרא", "ד,", "ז)", "אל", "יסוד", "מזבח", "העולה", "אשר", "פתח", "אהל", "מועד", "ההוא", "דפגע", "ברישא"]
def paragraph14 : List String := ["ת\"ר", "אל", "יסוד", "מזבח", "העולה", "ולא", "יסוד", "מזבח", "הפנימי"]
def paragraph15 : List String := ["אל", "יסוד", "מזבח", "העולה", "אין", "לו", "יסוד", "לפנימי", "עצמו"]
def paragraph16 : List String := ["אל", "יסוד", "מזבח", "העולה", "תן", "יסוד", "למזבח", "של", "עולה"]
def paragraph17 : List String := ["או", "אינו", "אלא", "מזבחה", "של", "עולה", "יהא", "ליסוד", "אמר", "ר'", "ישמעאל", "קל", "וחומר", "מה", "שיריים", "שאין", "מכפרין", "טעונין", "יסוד", "תחלת", "עולה", "שמכפרת", "אינו", "דין", "שטעונה", "יסוד"]
def paragraph19 : List String := ["א\"כ", "מה", "ת\"ל", "אל", "יסוד", "מזבח", "העולה", "תן", "יסוד", "למזבחה", "של", "עולה"]
def paragraph20 : List String := ["אמר", "מר", "אל", "יסוד", "מזבח", "ולא", "יסוד", "מזבח", "הפנימי", "הא", "מיבעי", "ליה", "לגופיה", "(ויקרא", "ד,", "ז)", "מאשר", "פתח", "אהל", "מועד", "נפקא"]
def paragraph21 : List String := ["אל", "יסוד", "מזבח", "העולה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph19 ++ paragraph20 ++ paragraph21
def context50bp13 : List String := ["אמר", "ר'", "מאיר", "קל", "וחומר", "ומה", "נבלת", "בהמה", "שמטמאה", "במגע", "ובמשא", "שחיטתה", "מטהרת", "טריפתה", "מטומאתה", "נבילת", "עוף", "שאין", "מטמא", "במגע", "ובמשא", "אינו", "דין", "שתהא", "שחיטתה", "מטהרת", "טריפתה", "מטומאתה", "מה", "מצינו", "בשחיטה", "שמכשרתה", "באכילה"]
def context51ap2 : List String := ["ר'", "יוסי", "אומר", "דיה", "כנבלת", "בהמה", "טהורה", "ששחיטתה", "מטהרתה", "ולא", "מליקתה"]
def context51ap17 : List String := ["או", "אינו", "אלא", "מזבחה", "של", "עולה", "יהא", "ליסוד", "אמר", "ר'", "ישמעאל", "קל", "וחומר", "מה", "שיריים", "שאין", "מכפרין", "טעונין", "יסוד", "תחלת", "עולה", "שמכפרת", "אינו", "דין", "שטעונה", "יסוד"]
def context51bp1 : List String := ["תן", "יסוד", "למזבח", "של", "עולה"]
def purifies (meir pinching : Bool) := !pinching || meir
inductive Support where
  | otherContext | communal | consequence | analogy
  deriving DecidableEq
def supports := [Support.otherContext, .otherContext, .communal, .consequence, .analogy, .communal]
def independent (verse availableAnalogy : Bool) := verse || availableAnalogy
def firstBase (outer nearest : Bool) := outer && nearest
abbrev stronger (remainder initial : Bool) := remainder = true → initial = true
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context50bp13.drop 1).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context51ap2.drop 0).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context51ap17.drop 9).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem bird (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 4 = ["אף", "מליקה", "שמכשרתה", "באכילה"] ∧
     (words.drop 13).take 4 = ["דיה", "כנבלת", "בהמה", "טהורה"] ∧
     (words.drop 26).take 3 = ["משחיטה", "דחולין", "קאתיין."]) ∧
    (purifies true p ≠ purifies false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem precedents  :
    ((words.drop 29).take 4 = ["דבר", "הלמד", "בבנין", "אב"] ∧
     (words.drop 46).take 7 = ["לן", "בדם", "כשר", "שהרי", "לן", "באימורין", "כשר"] ∧
     (words.drop 60).take 5 = ["יוצא", "הואיל", "ויוצא", "כשר", "בבמה"] ∧
     (words.drop 65).take 5 = ["טמא", "הואיל", "והותר", "בעבודת", "ציבור"] ∧
     (words.drop 70).take 5 = ["חוץ", "לזמנו", "הואיל", "ומרצה", "לפיגולו"] ∧
     (words.drop 75).take 6 = ["חוץ", "למקומו", "הואיל", "והוקש", "לחוץ", "לזמנו"] ∧
     (words.drop 85).take 5 = ["בהנך", "פסולין", "דחזו", "לעבודת", "ציבור"]) ∧
    (supports.length = 6 ∧ supports[2]? = some .communal ∧ supports[5]? = some .communal ∧ (supports.filter (· == .communal)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem basis (a : Bool) :
    ((words.drop 90).take 7 = ["וכי", "דנין", "דבר", "שלא", "בהכשירו", "מדבר", "שבהכשירו"] ∧
     (words.drop 97).take 5 = ["תנא", "מזאת", "תורת", "העולה", "ריבה"]) ∧
    (independent true a = true ∧ independent false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem remainder (o n : Bool) :
    ((words.drop 104).take 2 = ["שירי", "הדם"] ∧
     (words.drop 122).take 3 = ["ההוא", "דפגע", "ברישא"] ∧
     (words.drop 130).take 4 = ["ולא", "יסוד", "מזבח", "הפנימי"] ∧
     (words.drop 138).take 5 = ["אין", "לו", "יסוד", "לפנימי", "עצמו"] ∧
     (words.drop 147).take 5 = ["תן", "יסוד", "למזבח", "של", "עולה"]) ∧
    (firstBase o n = true ↔ o = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases n <;> decide

theorem initial (initial : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 165).take 6 = ["מה", "שיריים", "שאין", "מכפרין", "טעונין", "יסוד"] ∧
     (words.drop 171).take 7 = ["תחלת", "עולה", "שמכפרת", "אינו", "דין", "שטעונה", "יסוד"]) ∧
    (stronger true initial ↔ initial = true) := by
  refine ⟨by decide, ?_⟩
  cases initial <;> decide

theorem remainingUse (b : Bool) :
    ((words.drop 185).take 5 = ["תן", "יסוד", "למזבחה", "של", "עולה"] ∧
     (words.drop 206).take 5 = ["מאשר", "פתח", "אהל", "מועד", "נפקא"] ∧
     (words.drop 211).take 4 = ["אל", "יסוד", "מזבח", "העולה"]) ∧
    (((context51bp1.drop 0).take 5 = ["תן", "יסוד", "למזבח", "של", "עולה"]) ∧ (independent true b = true ∧ independent false b = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BirdPurificationAndAltarAnalogies
