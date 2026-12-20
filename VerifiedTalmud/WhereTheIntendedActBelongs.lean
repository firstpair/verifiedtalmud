import VerifiedTalmud.Catalog
/-! 14a:11. Rav Ashi quotes Rabbi Yehuda HaNasi in the name of Rabbi Yosei. Hold the time deviation fixed. Both mixed directions fail. A mere equality test would additionally admit the inside pair. Use the continuation’s distinction between the intended act and the item bearing the consequence. Compare the meat with the blood itself. -/
namespace Talmud.WhereTheIntendedActBelongs
open Catalog

def words : List String := ["היה", "עומד", "בחוץ", "ואמר", "הריני", "שוחט", "ע\"מ", "לשפוך", "שיריים", "למחר", "ולהקטיר", "אימורין", "למחר", "פיגל", "שמחשבה", "בחוץ", "בדבר", "הנעשה", "בחוץ"]
def context14ap9 : List String := ["ועוד", "הא", "אמר", "רב", "אשי", "ת\"ש", "רבי", "אומר", "משום", "רבי", "יוסי", "פיגל", "בדבר", "הנעשה", "בחוץ", "פיגל", "בדבר", "הנעשה", "בפנים", "לא", "פיגל"]
def context14ap10 : List String := ["כיצד", "היה", "עומד", "בחוץ", "ואמר", "הריני", "שוחט", "ע\"מ", "להזות", "מדמו", "למחר", "לא", "פיגל", "שמחשבה", "בחוץ", "בדבר", "הנעשה", "בפנים", "היה", "עומד", "בפנים", "ואמר", "הריני", "מזה", "ע\"מ", "להקטיר", "אימורין", "למחר", "ולשפוך", "שיריים", "למחר", "לא", "פיגל", "שמחשבה", "בפנים", "בדבר", "הנעשה", "בחוץ"]
def context14ap12 : List String := ["לשפוך", "שיריים", "לאיפגולי", "מאי", "אילימא", "לאיפגולי", "דם", "דם", "מי", "מיפגל", "והתנן", "אלו", "דברים", "שאין", "חייבין", "עליהן", "משום", "פיגול", "הקומץ", "והלבונה", "והקטורת", "ומנחת", "כהנים", "ומנחת", "נסכים", "ומנחת", "כהן", "משיח", "והדם"]
def context14ap13 : List String := ["אלא", "פשיטא", "לאפגולי", "בשר", "השתא", "ומה", "התם", "דלא", "חשיב", "ביה", "בבשר", "גופיה", "א\"ר", "יוסי", "מיפגל", "הכא", "דחשיב", "ביה", "בזבח", "גופיה", "לא", "כ\"ש", "דפיגל", "בירך", "ימין", "פיגל", "בירך", "שמאל"]


def qualifies (planningOutside actOutside : Bool) := planningOutside && actOutside
def affected (isMeat planned : Bool) := isMeat && planned

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context14ap9.drop 2).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabi» then decide ((context14ap9.drop 6).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context14ap9.drop 8).take 3 = ["משום", "רבי", "יוסי"]) else
  false

theorem bothOutside (p a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context14ap10.drop 13).take 5 = ["שמחשבה", "בחוץ", "בדבר", "הנעשה", "בפנים"] ∧
     (context14ap10.drop 33).take 5 = ["שמחשבה", "בפנים", "בדבר", "הנעשה", "בחוץ"] ∧
     (words.drop 4).take 9 = ["הריני", "שוחט", "ע\"מ", "לשפוך", "שיריים", "למחר", "ולהקטיר", "אימורין", "למחר"] ∧
     (words.drop 14).take 5 = ["שמחשבה", "בחוץ", "בדבר", "הנעשה", "בחוץ"]) ∧
    (qualifies p a ≠ (p == a) ↔ p = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem target (p a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context14ap12.drop 7).take 3 = ["דם", "מי", "מיפגל"] ∧
     (context14ap13.drop 0).take 4 = ["אלא", "פשיטא", "לאפגולי", "בשר"] ∧
     (words.drop 7).take 3 = ["לשפוך", "שיריים", "למחר"]) ∧
    (affected true (qualifies p a) ≠ affected false (qualifies p a) ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.WhereTheIntendedActBelongs
