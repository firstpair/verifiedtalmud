import VerifiedTalmud.Catalog
/-! 19a:1, 19a:4–5, 19a:8. Take the proposed size advantage as a hypothesis, not an established means of identification. If it holds strictly, choosing the stronger lamb favors her offspring in the proposed comparison with Rabbi Tarfon. In the full-condition reading test being male, opening the womb and priority of birth separately. A preceding caesarean can make the last test necessary. Distinguish being first in one respect from satisfying the complete sanctity requirement in this case. A womb-opening male after a caesarean separates the tests. -/
namespace Talmud.FirstInOneRespect
open Catalog

def paragraph1 : List String := ["דהך", "דלא", "ביכרה", "שביח", "טפי", "צריכא:"]
def paragraph4 : List String := ["תנו", "רבנן", "מכלל", "הצריך", "לפרט", "ומפרט", "הצריך", "לכלל", "כיצד", "(שמות", "יג,", "ב)", "קדש", "לי", "כל", "בכור", "יכול", "אפילו", "נקבה", "במשמע", "תלמוד", "לומר", "(דברים", "טו", "יט)", "זכר"]
def paragraph5 : List String := ["אי", "זכר", "יכול", "אפי'", "יצתה", "נקבה", "לפניו", "תלמוד", "לומר", "(שמות", "יג,", "יב)", "פטר", "רחם", "אי", "פטר", "רחם", "יכול", "אפילו", "יצא", "אחר", "יוצא", "דופן", "ת\"ל", "בכור"]
def paragraph8 : List String := ["רבינא", "אמר", "לעולם", "בכור", "לדבר", "אחד", "הוי", "בכור", "וסיפא", "ה\"ק", "אי", "סלקא", "דעתך", "יצא", "אחר", "יוצא", "דופן", "קדוש", "בכור", "דכתב", "רחמנא", "למה", "לי"]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph8
def context18bp19 : List String := ["ואי", "אשמועינן", "הא", "בהא", "קאמר", "רבי", "עקיבא", "דתרוייהו", "לא", "ביכרו", "אבל", "אחת", "ביכרה", "ואחת", "שלא", "ביכרה", "וילדו", "שני", "זכרים", "אימא", "מודי", "ליה", "לר'", "טרפון"]
def context19ap8 : List String := ["רבינא", "אמר", "לעולם", "בכור", "לדבר", "אחד", "הוי", "בכור", "וסיפא", "ה\"ק", "אי", "סלקא", "דעתך", "יצא", "אחר", "יוצא", "דופן", "קדוש", "בכור", "דכתב", "רחמנא", "למה", "לי"]
def stronger (a b : Nat) := max a b
def birth (male opens first : Bool) := male && opens && first
def oneKind (firstOpens firstMale : Bool) := firstOpens || firstMale
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context18bp19.drop 3).take 4 = ["בהא", "קאמר", "רבי", "עקיבא"]) else
  if p = «rabbi-tarfon» then decide ((context18bp19.drop 20).take 4 = ["מודי", "ליה", "לר'", "טרפון"]) else
  if p = «ravina-(i)» then decide ((context19ap8.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem strongerLamb (a b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 5 = ["דהך", "דלא", "ביכרה", "שביח", "טפי"]) ∧
    (b < a → stronger a b = a) := by
  refine ⟨by decide, ?_⟩
  unfold stronger; omega

theorem allThree  :
    ((words.drop 22).take 4 = ["יכול", "אפילו", "נקבה", "במשמע"] ∧
     (words.drop 51).take 4 = ["יצא", "אחר", "יוצא", "דופן"]) ∧
    (birth false true true = false ∧ birth true false true = false ∧ birth true true false = false ∧ birth true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem singleAspect  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 60).take 5 = ["בכור", "לדבר", "אחד", "הוי", "בכור"]) ∧
    (oneKind true false = true ∧ birth true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstInOneRespect
