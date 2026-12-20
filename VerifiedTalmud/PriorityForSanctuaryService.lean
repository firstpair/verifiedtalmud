import VerifiedTalmud.Catalog
/-! 47b:1, 47b:2, 47b:3, 47b:8, 47b:9–10. Use a numerical encoding of these three comparisons only. With equal service status the ability to bring the special bull breaks the tie. In the second comparison current service dominates the bull distinction. Even granting the former priest the next-day bit cannot reverse this ordering. The temporary impediment is expected to end by tomorrow, while the blemish in this example persists. Rank next-day fitness over the remaining tie breaker. Apply the priority question only when a second person can act. Mar Zutra and Rabbi Ḥanina ben Antigonos illustrate that priorities depend on what is at stake. Here the task is burial. Use the explicit prohibition for the high priest’s relatives with the prior restriction for others. In the resulting rule absence of another person to bury is decisive, irrespective of kinship. -/
namespace Talmud.PriorityForSanctuaryService
open Catalog

def paragraph1 : List String := ["ומרובה", "בגדים", "משוח", "בשמן", "המשחה", "עדיף", "דאילו", "משוח", "בשמן", "המשחה", "מביא", "פר", "הבא", "על", "כל", "המצות", "ואילו", "מרובה", "בגדים", "אין", "מביא"]
def paragraph2 : List String := ["משוח", "שעבר", "ומרובה", "בגדים", "מרובה", "בגדים", "עדיף", "דמרובה", "בגדים", "עביד", "עבודה", "ואילו", "משוח", "שעבר", "לאו", "בר", "עבודה", "הוא"]
def paragraph3 : List String := ["עבר", "מחמת", "קירויו", "ועבר", "מחמת", "מומו", "עבר", "מחמת", "קירויו", "עדיף", "דאילו", "האי", "חזי", "לעבודה", "למחר", "ואילו", "עבר", "מחמת", "מומו", "לא", "חזי", "לעבודה"]
def paragraph8 : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "בכהן", "גדול", "ונזיר", "כי", "קא", "אזלי", "בהדי", "הדדי", "אבל", "חד", "חד", "לחודיה", "בר", "איטמויי", "אינון", "מנא", "הני", "מילי"]
def paragraph9 : List String := ["דת\"ר", "(ויקרא", "כא,", "יא)", "על", "כל", "נפשות", "מת", "לא", "יבא", "במה", "הכתוב", "מדבר", "אי", "ברחוקים", "קל", "וחומר", "הוא", "ומה", "כהן", "הדיוט", "שהוא", "מיטמא", "לקרובים", "אינו", "מיטמא", "לרחוקים", "כהן", "גדול", "שאינו", "מיטמא", "לקרובים", "אינו", "דין", "שאינו", "מיטמא", "לרחוקים", "אלא", "בקרובים", "הכתוב", "מדבר"]
def paragraph10 : List String := ["ולאביו", "הוא", "דאינו", "מיטמא", "הא", "מיטמא", "הוא", "למת", "מצוה"]
def context47ap9 : List String := ["משוח", "בשמן", "המשחה"]
def context47bp7 : List String := ["ולענין", "טומאה", "סגן", "עדיף", "דתניא", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "למה", "תקנו", "סגן", "לכהן", "גדול", "שאם", "אירע", "בו", "פסול", "הרי", "נכנס", "ומשמש", "תחתיו"]
def context47bp6 : List String := ["והתני'", "משוח", "מלחמה", "קודם", "לסגן", "אמר", "מר", "זוטרא", "לענין", "החיותו", "משוח", "מלחמה", "עדיף", "מאי", "טעמ'", "דתלו", "ביה", "רבים"]
def context47ap6 : List String := ["מתני׳", "כהן", "גדול", "ונזיר", "אין", "מיטמאין", "לקרוביהן", "אבל", "מיטמאין", "למת", "מצוה", "היו", "מהלכין", "בדרך", "ומצאו", "מת", "מצוה", "רבי", "אליעזר", "אומר", "יטמא", "כהן", "גדול", "ואל", "יטמא", "נזיר", "וחכמים", "אומרים", "יטמא", "נזיר", "ואל", "יטמא", "כהן", "הדיוט"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph8 ++ paragraph9 ++ paragraph10

def rank (active nextDay bull : Bool) : Nat :=
  (if active then 4 else 0) + (if nextDay then 2 else 0) + (if bull then 1 else 0)
def actsAlone (alone priority : Bool) := alone || !priority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((context47bp7.drop 5).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  if p = «mar-zutra» then decide ((context47bp6.drop 5).take 3 = ["אמר", "מר", "זוטרא"]) else
  false

theorem anointed (t : Bool) :
    ((context47ap9.drop 0).take 3 = ["משוח", "בשמן", "המשחה"] ∧
     (words.drop 2).take 4 = ["משוח", "בשמן", "המשחה", "עדיף"] ∧
     (words.drop 16).take 5 = ["ואילו", "מרובה", "בגדים", "אין", "מביא"]) ∧
    (rank true t false < rank true t true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem office (t u : Bool) :
    ((words.drop 28).take 11 = ["דמרובה", "בגדים", "עביד", "עבודה", "ואילו", "משוח", "שעבר", "לאו", "בר", "עבודה", "הוא"]) ∧
    (rank false t true < rank true u false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases u <;> decide

theorem tomorrow (a b : Bool) :
    ((words.drop 49).take 5 = ["דאילו", "האי", "חזי", "לעבודה", "למחר"]) ∧
    (rank false false a < rank false true b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem alone (p : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 69).take 12 = ["כי", "קא", "אזלי", "בהדי", "הדדי", "אבל", "חד", "חד", "לחודיה", "בר", "איטמויי", "אינון"]) ∧
    (actsAlone true p = true ∧ actsAlone false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem exception (relative unattended : Bool) :
    ((context47ap6.drop 4).take 7 = ["אין", "מיטמאין", "לקרוביהן", "אבל", "מיטמאין", "למת", "מצוה"] ∧
     (words.drop 121).take 4 = ["אלא", "בקרובים", "הכתוב", "מדבר"] ∧
     (words.drop 129).take 5 = ["הא", "מיטמא", "הוא", "למת", "מצוה"]) ∧
    (((relative && unattended) || (!relative && unattended)) = unattended) := by
  refine ⟨by decide, ?_⟩
  cases relative <;> cases unattended <;> decide

end Talmud.PriorityForSanctuaryService
