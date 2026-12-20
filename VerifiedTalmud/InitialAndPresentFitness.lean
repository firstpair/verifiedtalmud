import VerifiedTalmud.Catalog
/-! 112a:7, 112a:11–12, 112a:13–14, 112a:15. On Rabbi Yehuda HaNasi’s reading, contrast replacement after loss with a pair set aside as security. Follow the argument from Rav Huna in Rav’s name in treating the reserve as destined for a burnt offering for outside liability. Assume one animal was used. Use eligibility for presentation as an altar offering at the entrance. If that initial test fails, later circumstances cannot by themselves produce the liability modeled here. Distinguish present eligibility for service from the earlier entrance test, allowing that a defect could supervene after consecration. Hold current fitness false and code the temporary blemish as allowing future fitness. A lesser prohibition on Rabbi Shimon’s view can coexist with the absence of liability to excision. -/
namespace Talmud.InitialAndPresentFitness
open Catalog

def paragraph7 : List String := ["והכי", "קאמר", "טעמא", "דאבדה", "הא", "הפריש", "שתי", "חטאות", "לאחריות", "חדא", "מינייהו", "מעיקרא", "עולה", "היא"]
def paragraph11 : List String := ["מתני׳", "פרת", "חטאת", "ששרפה", "חוץ", "מגתה", "וכן", "שעיר", "המשתלח", "שהקריב", "בחוץ", "פטור"]
def paragraph12 : List String := ["שנאמר", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "לא", "הביאו", "כל", "שאין", "ראוי", "לבא", "אל", "פתח", "אהל", "מועד", "אין", "חייבין", "עליו"]
def paragraph13 : List String := ["הרובע", "והנרבע", "והמוקצה", "והנעבד", "והמחיר", "[והאתנן]", "והכלאים", "והטריפה", "ויוצא", "דופן", "שהקריבן", "בחוץ", "פטור"]
def paragraph14 : List String := ["שנאמר", "(ויקרא", "יז,", "ד)", "לפני", "משכן", "ה'", "כל", "שאין", "ראוי", "לבא", "לפני", "משכן", "ה'", "אין", "חייבין", "עליו"]
def paragraph15 : List String := ["בעלי", "מומין", "בין", "בעלי", "מומין", "קבועין", "בין"]
def context112ap6 : List String := ["למה", "הדבר", "דומה", "למה", "לי", "הא", "מני", "רבי", "היא", "דאמר", "אבודה", "בשעת", "הפרשה", "מתה"]
def context112ap8 : List String := ["וכדרב", "הונא", "אמר", "רב", "דאמר", "רב", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לעולה"]
def context112bp1 : List String := ["בעלי", "מומין", "עוברין", "שהקריבן", "בחוץ", "פטור", "ר\"ש", "אומר", "בעלי", "מומין", "קבועין", "פטור", "בעלי", "מומין", "עוברין", "חייב", "בלא", "תעשה"]
def words : List String := paragraph7 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def usedOutside (initial current : Bool) := initial && current
def unused (lostAtSeparation : Bool) := !lostAtSeparation
def lesserBan (shimon futureFit : Bool) := shimon && futureFit

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context112ap6.drop 5).take 4 = ["הא", "מני", "רבי", "היא"]) else
  if p = «rav-huna» then decide ((context112ap8.drop 5).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((context112ap8.drop 2).take 2 = ["אמר", "רב"]) else
  if p = «shimon-bar-yochai» then decide ((context112bp1.drop 6).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem insurance (l : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 12 = ["טעמא", "דאבדה", "הא", "הפריש", "שתי", "חטאות", "לאחריות", "חדא", "מינייהו", "מעיקרא", "עולה", "היא"]) ∧
    (usedOutside true (unused l) ≠ usedOutside true false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem noEntrance (c : Bool) :
    ((words.drop 20).take 6 = ["וכן", "שעיר", "המשתלח", "שהקריב", "בחוץ", "פטור"] ∧
     (words.drop 36).take 11 = ["כל", "שאין", "ראוי", "לבא", "אל", "פתח", "אהל", "מועד", "אין", "חייבין", "עליו"]) ∧
    (usedOutside false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem secondTest (i c : Bool) :
    ((words.drop 53).take 7 = ["והכלאים", "והטריפה", "ויוצא", "דופן", "שהקריבן", "בחוץ", "פטור"] ∧
     (words.drop 67).take 10 = ["כל", "שאין", "ראוי", "לבא", "לפני", "משכן", "ה'", "אין", "חייבין", "עליו"]) ∧
    (usedOutside i c ≠ i ↔ i = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

theorem temporaryDefect (s f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context112bp1.drop 12).take 6 = ["בעלי", "מומין", "עוברין", "חייב", "בלא", "תעשה"] ∧
     (words.drop 77).take 7 = ["בעלי", "מומין", "בין", "בעלי", "מומין", "קבועין", "בין"]) ∧
    ((usedOutside true false = false ∧ lesserBan s f = true) ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.InitialAndPresentFitness
