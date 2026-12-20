import VerifiedTalmud.Catalog
/-! 98a:2–4, 98a:5, 98a:6, 98a:7–8, 98a:9. Reserve one death for an admission and one for uncertainty. Without denial or survivors the first arrangement requires precisely two animals, whether the periods are half days or full days. The survivor allows a swap of borrowed and rented status with the uncertain death. Hold the number denied fixed and add one survivor without adding a third death requiring an answer. His additional outright denial requires another animal apart from the admitted and uncertain deaths. This raises the count by exactly one for either survivor count. One delivery is denied outright. The other two deaths are conceded, with liability admitted for one and its timing uncertain for the other. In the continuation only one delivery is denied. Keep two other slots for the admitted and the uncertain loss. With a survivor this requires at least four, and the example attains the bound. -/
namespace Talmud.CountingCowsUnderPartialAdmission
open Catalog

def paragraph2 : List String := ["משכחת", "לה", "רישא", "בב'", "וסיפא", "בג'"]
def paragraph3 : List String := ["רישא", "בב'", "דא\"ל", "ב'", "פרות", "מסרתי", "לך", "פלגיה", "דיומא", "בשאילה", "ופלגיה", "דיומא", "בשכירות", "אי", "נמי", "חד", "יומא", "בשאילה", "וחד", "יומא", "בשכירות", "ומתו", "תרוייהו", "בעידן", "שאילה"]
def paragraph4 : List String := ["וא\"ל", "שואל", "חדא", "אין", "בעידן", "שאילה", "מתה", "ואידך", "לא", "ידענא", "אי", "בעידן", "שאילה", "מתה", "ואי", "בעידן", "שכירות", "מתה", "דמתוך", "שאינו", "יכול", "לישבע", "משלם"]
def paragraph5 : List String := ["וסיפא", "בג'", "דא\"ל", "ג'", "פרות", "נתתי", "לך", "ב'", "בשאילה", "ואחת", "בשכירות", "ומתו", "הני", "תרתי", "דשאילה", "ואמר", "ליה", "שואל", "אין", "חדא", "דשאילה", "מתה", "אידך", "לא", "ידענא", "אי", "דשאילה", "מתה", "ודקיימא", "דשכירות", "היא", "אי", "דשכירות", "מתה", "והא", "דקיימא", "דשאילה", "היא", "ומתוך", "שאינו", "יכול", "לישבע", "משלם"]
def paragraph6 : List String := ["ולרמי", "בר", "חמא", "דאמר", "ד'", "שומרים", "צריכין", "כפירה", "במקצת", "והודאה", "במקצת", "משכחת", "לה", "רישא", "בג'", "וסיפא", "בד'"]
def paragraph7 : List String := ["רישא", "בג'", "דאמר", "ליה", "ג'", "פרות", "נתתי", "לך", "פלגיה", "דיומא", "בשאלה", "ופלגיה", "דיומא", "בשכירות", "אי", "נמי", "חד", "יומא", "בשאלה", "וחד", "יומא", "בשכירות", "ומתו", "ג'", "כולהו", "בעידן", "שאילה"]
def paragraph8 : List String := ["וא\"ל", "שואל", "חדא", "לא", "היו", "דברים", "מעולם", "וחדא", "אין", "בעידן", "שאילה", "מתה", "ואידך", "לא", "ידענא", "אי", "בעידן", "שאילה", "מתה", "ואי", "בעידן", "שכירות", "מתה", "דמתוך", "שאינו", "יכול", "לישבע", "משלם"]
def paragraph9 : List String := ["סיפא", "בד'", "דא\"ל", "ד'", "פרות", "נתתי", "לך", "ג'", "בשאלה", "חדא", "בשכירות", "ומתו", "הנך", "ג'", "דשאלה", "וא\"ל"]
def context98ap1 : List String := ["דאמר", "רבא", "מנה", "לי", "בידך", "והלה", "אומר", "אין", "לך", "בידי", "אלא", "חמשים", "והשאר", "איני", "יודע", "מתוך", "שאינו", "יכול", "לישבע", "משלם"]
def context98bp1 : List String := ["שואל", "חדא", "להד\"מ", "וחדא", "אין", "דשאלה", "מתה", "ואידך", "לא", "ידענא", "אי", "דשכירות", "מתה", "ודקיימא", "דשאלה", "או", "דשאלה", "מתה", "ודקיימא", "דשכירות", "דמתוך", "שאינו", "יכול", "לישבע", "משלם:"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def herd (denied survivors : Nat) := denied + 1 + 1 + survivors
def disputedDeaths (denied survivors : Nat) := herd denied survivors - denied - survivors

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context98ap1.drop 0).take 2 = ["דאמר", "רבא"]) else
  if p = «rami-b-hama» then decide ((words.drop 97).take 3 = ["ולרמי", "בר", "חמא"]) else
  false

theorem time (d s : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["רישא", "בב'", "וסיפא", "בג'"] ∧
     (words.drop 27).take 4 = ["ומתו", "תרוייהו", "בעידן", "שאילה"] ∧
     (words.drop 33).take 8 = ["חדא", "אין", "בעידן", "שאילה", "מתה", "ואידך", "לא", "ידענא"]) ∧
    (herd d s = 2 ↔ d = 0 ∧ s = 0) := by
  refine ⟨by decide, ?_⟩
  unfold herd
  omega

theorem identity (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 61).take 4 = ["ב'", "בשאילה", "ואחת", "בשכירות"] ∧
     (words.drop 79).take 13 = ["אי", "דשאילה", "מתה", "ודקיימא", "דשכירות", "היא", "אי", "דשכירות", "מתה", "והא", "דקיימא", "דשאילה", "היא"]) ∧
    (herd d 1 = herd d 0 + 1 ∧ disputedDeaths d 1 = disputedDeaths d 0) := by
  refine ⟨by decide, ?_⟩
  unfold disputedDeaths herd
  omega

theorem extraDenial (d s : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 103).take 5 = ["צריכין", "כפירה", "במקצת", "והודאה", "במקצת"] ∧
     (words.drop 110).take 4 = ["רישא", "בג'", "וסיפא", "בד'"]) ∧
    (herd (d+1) s = herd d s + 1 ∧ disputedDeaths (d+1) s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold disputedDeaths herd
  omega

theorem three :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 136).take 5 = ["ומתו", "ג'", "כולהו", "בעידן", "שאילה"] ∧
     (words.drop 143).take 13 = ["חדא", "לא", "היו", "דברים", "מעולם", "וחדא", "אין", "בעידן", "שאילה", "מתה", "ואידך", "לא", "ידענא"]) ∧
    (herd 1 0 = 3 ∧ disputedDeaths 1 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem four (d s : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (context98bp1.drop 0).take 3 = ["שואל", "חדא", "להד\"מ"] ∧
     (words.drop 176).take 8 = ["ג'", "בשאלה", "חדא", "בשכירות", "ומתו", "הנך", "ג'", "דשאלה"]) ∧
    (0 < d → 0 < s → 4 ≤ herd d s ∧ (herd d s = 4 ↔ d = 1 ∧ s = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold herd
  omega

end Talmud.CountingCowsUnderPartialAdmission
