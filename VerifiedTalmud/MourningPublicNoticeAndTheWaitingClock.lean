import VerifiedTalmud.Catalog
/-! 41b:1, 41b:2, 41b:5–7, 41b:19. In this list the widow must observe mourning. Isolate that bar during the stated period with other impediments held absent. For marriage the concern is the underlying brother’s-wife prohibition. For early ḥalitza the proposed concern in defense of Rabbi Yoḥanan needs the additional risk of public misunderstanding. Test exposure to an erroneous priestly disqualification and a claim to support that could be lost. The stated combination evades both suggested grounds. Use completed months counted from death. An earlier ḥalitza leaves only the balance and one after the period adds no delay. -/
namespace Talmud.MourningPublicNoticeAndTheWaitingClock
open Catalog

def paragraph1 : List String := ["מפני", "האיבול:"]
def paragraph2 : List String := ["גמ׳", "בשלמא", "לא", "תתייבם", "שמא", "יהיה", "הולד", "בן", "קיימא", "וקא", "פגע", "באיסור", "אשת", "אח", "דאורייתא", "אלא", "לא", "תחלוץ", "אמאי"]
def paragraph5 : List String := ["ונצרכה", "דלמא", "איכא", "דהואי", "בחליצה", "ולא", "הוי", "בהכרזה", "ומפסלוה", "מן", "הכהונה"]
def paragraph6 : List String := ["תינח", "אלמנה", "גרושה", "מאי", "איכא", "למימר", "משום", "דמפסיד", "לה", "מזונות"]
def paragraph7 : List String := ["תינח", "נשואה", "ארוסה", "גרושה", "מאי", "איכא", "למימר"]
def paragraph19 : List String := ["ת\"ר", "יבמה", "שחלצו", "לה", "אחים", "בתוך", "שלשה", "צריכה", "להמתין", "שלשה", "חדשים"]
def context41ap20 : List String := ["ר'", "יוסי", "אומר", "כל", "הנשים", "יתארסו", "חוץ", "מן", "האלמנה"]
def context41bp3 : List String := ["לימא", "תיהוי", "תיובתא", "דר\"י", "דאמר", "חליצת", "מעוברת", "שמה", "חליצה", "ולאו", "מי", "אותביניה", "לר'", "יוחנן", "חדא", "זימנא", "לימא", "מהא", "נמי", "תיהוי", "תיובתא"]
def context41bp4 : List String := ["לא", "הכא", "היינו", "טעמא", "שמא", "יהא", "ולד", "בן", "קיימא", "ונמצאת", "אתה", "מצריכה", "כרוז", "לכהונה"]
def context42ap1 : List String := ["לאחר", "ג'", "אין", "צריכה", "להמתין", "ג'", "חדשים"]
def context42ap2 : List String := ["הוי", "הג'", "חדשים", "שאמרו", "משעת", "מיתת", "הבעל", "ולא", "משעת", "חליצת", "היבם"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph19

def concerns (eligible married : Bool) := eligible || married
def remaining (sinceDeath : Nat) := 3 - sinceDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context41ap20.drop 1).take 2 = ["יוסי", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context41bp3.drop 13).take 3 = ["יוחנן", "חדא", "זימנא"]) else
  false

theorem widowException (widow mourning : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 2 = ["מפני", "האיבול:"]) ∧
    ((!(widow && mourning)) ≠ true ↔ widow = true ∧ mourning = true) := by
  refine ⟨by decide, ?_⟩
  cases widow <;> cases mourning <;> decide

theorem differentActions (possible risk : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context41bp4.drop 9).take 5 = ["ונמצאת", "אתה", "מצריכה", "כרוז", "לכהונה"] ∧
     (words.drop 6).take 5 = ["שמא", "יהיה", "הולד", "בן", "קיימא"] ∧
     (words.drop 17).take 4 = ["אלא", "לא", "תחלוץ", "אמאי"]) ∧
    (possible ≠ (possible && risk) ↔ possible = true ∧ risk = false) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> cases risk <;> decide

theorem missingBothGrounds (eligible married : Bool) :
    ((context41bp4.drop 9).take 5 = ["ונמצאת", "אתה", "מצריכה", "כרוז", "לכהונה"] ∧
     (words.drop 26).take 3 = ["ולא", "הוי", "בהכרזה"] ∧
     (words.drop 38).take 4 = ["משום", "דמפסיד", "לה", "מזונות"] ∧
     (words.drop 44).take 5 = ["ארוסה", "גרושה", "מאי", "איכא", "למימר"]) ∧
    (concerns eligible married = false ↔ eligible = false ∧ married = false) := by
  refine ⟨by decide, ?_⟩
  cases eligible <;> cases married <;> decide

theorem noRestart (d : Nat) :
    ((context42ap1.drop 2).take 5 = ["אין", "צריכה", "להמתין", "ג'", "חדשים"] ∧
     (context42ap2.drop 4).take 7 = ["משעת", "מיתת", "הבעל", "ולא", "משעת", "חליצת", "היבם"] ∧
     (words.drop 54).take 6 = ["בתוך", "שלשה", "צריכה", "להמתין", "שלשה", "חדשים"]) ∧
    (d + remaining d = max d 3) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

end Talmud.MourningPublicNoticeAndTheWaitingClock
