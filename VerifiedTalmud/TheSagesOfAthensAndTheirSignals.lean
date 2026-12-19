import VerifiedTalmud.Catalog
/-! 8b:5–21. The emperor’s commission leads Rabbi Yehoshua through an ambiguous bargain, a disguised gesture, reversed footprints and a greeting addressed to everyone. For the guards let true mean entry, with the sandal either normal or reversed. Model just the undirected greeting for the two groups. Neither observation fixes which alternative was intended. The peg and bundle give counterexamples. Other riddles are met by impossible requests, a demand for measurement, an analogy or a demonstration with the mat. In the eggs and cheeses exchange hide the parent’s color. In the ship episode hide whether the companions will actually join the observer. The displayed item or bed count remains the same for either value. -/
namespace Talmud.TheSagesOfAthensAndTheirSignals
open Catalog

def paragraph5 : List String := ["והא", "חכימי", "אינהו", "אנן", "חכימינן", "מינייהו", "אי", "חכימת", "זיל", "זכינהו", "ואיתינהו", "לי", "אמר", "ליה", "כמה", "הוו", "שיתין", "גברי"]
def paragraph6 : List String := ["אמר", "ליה", "עביד", "לי", "ספינתא", "דאית", "בה", "שיתין", "בתי", "וכל", "ביתא", "אית", "בה", "שיתין", "ביסתרקי", "עבד", "ליה", "כי", "מטא", "להתם", "[על]", "לבי", "טבחא", "אשכחיה", "לההוא", "גברא", "דקא", "פשיט", "חיותא", "א\"ל", "רישך", "לזבוני", "א\"ל", "אין", "א\"ל", "בכמה", "א\"ל", "בפלגא", "דזוזא", "יהב", "ליה"]
def paragraph7 : List String := ["לסוף", "א\"ל", "אנא", "רישא", "דחיותא", "אמרי", "לך", "אמר", "ליה", "אי", "בעית", "דאישבקך", "סגי", "אחוי", "לי", "פיתחא", "דבי", "אתונא", "א\"ל", "מסתפינא", "דכל", "דמחוי", "קטלי", "ליה", "א\"ל", "דרי", "כריכא", "דקניא", "וכי", "מטית", "להתם", "זקפה", "כמאן", "דקא", "מתפח"]
def paragraph8 : List String := ["אזל", "אשכח", "דרבנאי", "מגואי", "ודרבנאי", "מבראי", "דאי", "חזו", "כרעא", "דעיילא", "קטלי", "להו", "לבראי", "ודנפקא", "קטלי", "להו", "לגואי"]
def paragraph9 : List String := ["אפכה", "לסנדליה", "קטלי", "להו", "לגואי", "אפכה", "לסנדליה", "קטלי", "להו", "לכולהו"]
def paragraph10 : List String := ["[אזל]", "אשכח", "ינוקי", "מלעיל", "סבי", "מלתחת", "אמר", "אי", "יהיבנא", "שלמא", "להני", "קטלי", "לי", "הני", "סברי", "אנן", "עדיפינן", "דאנן", "קשינן", "טפי", "ואינהו", "דרדקי"]
def paragraph11 : List String := ["אמר", "שלמא", "לכו", "אמרו", "ליה", "מאי", "עבידתיך", "אמר", "להו", "(אנא)", "חכימא", "דיהודאי", "אנא", "בעינא", "למיגמר", "חכמתא", "מינייכו", "אי", "הכי", "ניבעי", "לך", "אמר", "להו", "לחיי", "אי", "זכיתו", "[לי]", "כל", "דבעיתו", "עבידו", "בי", "ואי", "זכינא", "בכו", "איכלו", "גבאי", "בספינתא"]
def paragraph12 : List String := ["א\"ל", "ההוא", "גברא", "דאזיל", "ובעי", "אתתא", "ולא", "יהבו", "ליה", "מאי", "חזי", "ליה", "דאזיל", "היכא", "דמדלו", "מיניה", "שקל", "סיכתא", "דצה", "לתתאי", "לא", "עאל", "לעילאי", "עאל", "אמר", "האי", "נמי", "מיתרמי", "בת", "מזליה"]
def paragraph13 : List String := ["גברא", "דאוזיף", "וטריף", "מאי", "חזא", "דהדר", "אוזיף", "אמר", "להו", "גברא", "אזל", "לאגמא", "קטל", "קמא", "טונא", "ולא", "מצי", "ביה", "קטיל", "ומנח", "עילויה", "עד", "דאיתרמי", "איניש", "מדלי", "ליה"]
def paragraph14 : List String := ["אמרו", "ליה", "אימא", "לן", "מילי", "דבדיאי", "אמר", "להו", "הוה", "ההוא", "כודניתא", "דילידא", "והוה", "תלי", "ליה", "פיתקא", "וכתב", "ביה", "דמסיק", "בבי", "אבא", "מאה", "אלפא", "זוזי", "אמרו", "ליה", "וכודניתא", "מי", "ילדה", "אמר", "להו", "הי", "ניהו", "מילי", "דבדיאי"]
def paragraph15 : List String := ["מילחא", "כי", "סריא", "במאי", "מלחי", "לה", "אמר", "להו", "בסילתא", "דכודניתא", "ומי", "איכא", "סילתא", "לכודנתא", "ומילחא", "מי", "סרי"]
def paragraph16 : List String := ["בני", "לן", "ביתא", "באוירא", "דעלמא", "אמר", "שם", "תלא", "בין", "רקיעא", "לארעא", "אמר", "להו", "אסיקו", "לי", "ליבני", "וטינא", "מציעתיה", "דעלמא", "היכא", "זקפה", "לאצבעתיה", "אמר", "להו", "הכא", "א\"ל", "ומי", "יימר", "אייתו", "אשלי", "ומשחו"]
def paragraph17 : List String := ["אית", "לן", "בירא", "בדברא", "עיילא", "למתא", "א\"ל", "אפשילו", "לי", "חבלי", "מפארי", "ואעייליה", "אית", "לן", "ריחיא", "דתבירא", "חייטיה", "אמר", "כרוכו", "לי", "מיניה", "גרדי", "ואיחייטיה"]
def paragraph18 : List String := ["משרא", "דסכיני", "במאי", "קטלי", "בקרנא", "דחמרא", "ומי", "איכא", "קרנא", "לחמרא", "ומי", "איכא", "משרא", "דסכיני"]
def paragraph19 : List String := ["אייתו", "ליה", "תרי", "ביעי", "א\"ל", "הי", "דזגתא", "אוכמתי", "והי", "דזגתא", "חיוורתי", "אייתי", "להו", "איהו", "תרי", "גביני", "אמר", "להו", "הי", "דעיזא", "אוכמתי", "והי", "דעיזא", "חיוורתי"]
def paragraph20 : List String := ["ורצוצא", "דמית", "מהיכא", "נפיק", "רוחיה", "מהיכא", "דעל", "נפק", "אחוי", "לן", "מנא", "דלא", "שוי", "חביליה", "אייתו", "(כל", "חד", "וחד)", "בודיא", "פשטוה", "לא", "הוה", "עייל", "בתרעא", "אמר", "להו", "אייתו", "מרי", "סיתרוה", "היינו", "מנא", "דלא", "שוו", "חביליה"]
def paragraph21 : List String := ["איתינהו", "כל", "חד", "וחד", "כי", "חזי", "שיתין", "ביסתרקי", "אמר", "כולהו", "חבראי", "להכא", "אתו", "אמר", "ליה", "לספונא", "שרי", "ספינתך", "בהדי", "דקאתו", "שקל", "עפרא", "מעפרייהו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def context8bp4 : List String := ["א\"ל", "קיסר", "לרבי", "יהושע", "בן", "חנניה", "נחש", "לכמה", "מיעבר", "ומוליד", "א\"ל", "לשב", "שני", "והא", "סבי", "דבי", "אתונא", "ארבעינהו", "ואוליד", "לתלת", "הנהו", "מיעברי", "הוו", "מעיקרא", "ד'", "[שנין]", "והא", "קמשמשי", "שמושי", "אינהו", "נמי", "משמשי", "כאדם"]
inductive Signal where
  | sandals | greeting | eggs | cheese | mattresses
  deriving DecidableEq
def observable (s : Signal) (fact reversed : Bool) : Nat :=
  match s with
  | .sandals => if fact != reversed then 1 else 0
  | .greeting => 2
  | .eggs | .cheese => 1
  | .mattresses => 60
def identifies (s : Signal) :=
  ∀ a b x y, observable s a x = observable s b y → a = b
def beds (rooms perRoom : Nat) := rooms * perRoom
def inPassage (p : Person) : Bool :=
  if p = «caesar1» then decide ((context8bp4.drop 1).take 1 = ["קיסר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context8bp4.drop 2).take 4 = ["לרבי", "יהושע", "בן", "חנניה"]) else
  false

theorem textualCase  :
    (inPassage «caesar1» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 2 = ["ואיתינהו", "לי"] ∧
     (words.drop 16).take 2 = ["שיתין", "גברי"] ∧
     (words.drop 25).take 8 = ["שיתין", "בתי", "וכל", "ביתא", "אית", "בה", "שיתין", "ביסתרקי"] ∧
     (words.drop 48).take 2 = ["רישך", "לזבוני"] ∧
     (words.drop 61).take 5 = ["אנא", "רישא", "דחיותא", "אמרי", "לך"] ∧
     (words.drop 90).take 4 = ["זקפה", "כמאן", "דקא", "מתפח"] ∧
     (words.drop 100).take 4 = ["דאי", "חזו", "כרעא", "דעיילא"] ∧
     (words.drop 111).take 2 = ["אפכה", "לסנדליה"] ∧
     (words.drop 123).take 4 = ["ינוקי", "מלעיל", "סבי", "מלתחת"] ∧
     (words.drop 143).take 3 = ["אמר", "שלמא", "לכו"] ∧
     (words.drop 177).take 3 = ["איכלו", "גבאי", "בספינתא"]) ∧
    (beds 60 60 = 3600 ∧ ¬ identifies .sandals ∧ ¬ identifies .greeting) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    have bad := h true false true false rfl
    contradiction
  · intro h
    have bad := h true false false false rfl
    contradiction

theorem consequence (s : Signal) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 198).take 6 = ["דצה", "לתתאי", "לא", "עאל", "לעילאי", "עאל"] ∧
     (words.drop 231).take 5 = ["עד", "דאיתרמי", "איניש", "מדלי", "ליה"] ∧
     (words.drop 240).take 2 = ["מילי", "דבדיאי"] ∧
     (words.drop 285).take 3 = ["ומילחא", "מי", "סרי"] ∧
     (words.drop 301).take 4 = ["אסיקו", "לי", "ליבני", "וטינא"] ∧
     (words.drop 316).take 3 = ["אייתו", "אשלי", "ומשחו"] ∧
     (words.drop 326).take 4 = ["אפשילו", "לי", "חבלי", "מפארי"] ∧
     (words.drop 337).take 4 = ["כרוכו", "לי", "מיניה", "גרדי"] ∧
     (words.drop 352).take 4 = ["ומי", "איכא", "משרא", "דסכיני"] ∧
     (words.drop 358).take 2 = ["תרי", "ביעי"] ∧
     (words.drop 370).take 2 = ["תרי", "גביני"] ∧
     (words.drop 385).take 3 = ["מהיכא", "דעל", "נפק"] ∧
     (words.drop 400).take 4 = ["לא", "הוה", "עייל", "בתרעא"] ∧
     (words.drop 415).take 7 = ["כל", "חד", "וחד", "כי", "חזי", "שיתין", "ביסתרקי"]) ∧
    ((s = .eggs ∨ s = .cheese ∨ s = .mattresses) → (∀ a b x y, observable s a x = observable s b y) ∧ ¬ identifies s) := by
  refine ⟨by decide, ?_⟩
  intro h
  have same : ∀ a b x y, observable s a x = observable s b y := by
    rcases h with rfl | rfl | rfl <;> intros <;> rfl
  refine ⟨same, ?_⟩
  intro unique
  have bad := unique true false false false (same _ _ _ _)
  contradiction

end Talmud.TheSagesOfAthensAndTheirSignals
