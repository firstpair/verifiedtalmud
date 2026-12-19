import VerifiedTalmud.Catalog
/-! 57b:1–2. Restrict the comparison to qualifying false theft claims proved by witnesses. The unpaid guardian can owe double on an ordinary claim. The paid guardian cannot obtain the same exemption by merely reporting ordinary theft. Rav Yosef counts the concealed armed bandit as a thief. The next answer allows the paid keeper’s exceptional claim, distinguishing breadth of coverage from the mere existence of a double-payment case. -/
namespace Talmud.ArmedRobberAndAnExceptionalClaim
open Catalog

def paragraph1 : List String := ["לא", "אם", "אמרת", "בשומר", "חנם", "שכן", "משלם", "תשלומי", "כפל", "תאמר", "בשומר", "שכר", "שאינו", "משלם", "תשלומי", "כפל"]
def paragraph2 : List String := ["ואי", "ס\"ד", "לסטים", "מזויין", "גנב", "הוא", "נמצא", "בשומר", "שכר", "משלם", "תשלומי", "כפל", "בטוען", "טענת", "לסטים", "מזויין"]

def words : List String := paragraph1 ++ paragraph2
def context57ap13 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "ואת", "לא", "תסברא", "דשומר", "אבידה", "כשומר", "חנם", "דמי", "והא", "אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "הטוען", "טענת", "גנב", "באבידה", "משלם", "תשלומי", "כפל", "ואי", "ס\"ד", "שומר", "שכר", "הוי", "אמאי", "משלם", "תשלומי", "כפל", "קרנא", "בעי", "שלומי"]
def context57ap16 : List String := ["א\"ל", "שאני", "אומר", "לסטים", "מזויין", "כיון", "דמיטמר", "מאינשי", "גנב", "הוא"]
def context57bp3 : List String := ["א\"ל", "הכי", "קאמר", "לא", "אם", "אמרת", "בשומר", "חנם", "שכן", "משלם", "תשלומי", "כפל", "בכל", "טענותיו", "תאמר", "בשומר", "שכר", "שאינו", "משלם", "תשלומי", "כפל", "אלא", "בטוען", "טענת", "לסטים", "מזויין"]
def double (paid armed thief : Bool) :=
  if paid then armed && thief else true
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context57ap13.drop 2).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (t : Bool) :
    ((words.drop 5).take 4 = ["שכן", "משלם", "תשלומי", "כפל"] ∧
     (words.drop 10).take 6 = ["בשומר", "שכר", "שאינו", "משלם", "תשלומי", "כפל"]) ∧
    (double false false t = true ∧ double true false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 4 = ["לסטים", "מזויין", "גנב", "הוא"] ∧
     (words.drop 22).take 6 = ["נמצא", "בשומר", "שכר", "משלם", "תשלומי", "כפל"]) ∧
    (((context57ap16.drop 5).take 5 = ["כיון", "דמיטמר", "מאינשי", "גנב", "הוא"] ∧ (context57bp3.drop 21).take 5 = ["אלא", "בטוען", "טענת", "לסטים", "מזויין"]) ∧ (double true true t ≠ double true false t ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ArmedRobberAndAnExceptionalClaim
