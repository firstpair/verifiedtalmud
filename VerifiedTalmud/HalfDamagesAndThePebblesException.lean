import VerifiedTalmud.Catalog
/-! 41b:1–6. Keep Yose’s ransom example distinct from damages. For positive even damages compare the half amount with the excess-payment threshold. Ordinary half damages are a fine while the pebbles case is monetary. Test both at an identical positive half amount. -/
namespace Talmud.HalfDamagesAndThePebblesException
open Catalog

def paragraph1 : List String := ["הא", "מני", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "תם", "משלם", "חצי", "כופר"]
def paragraph2 : List String := ["ת\"ש", "המית", "שורי", "את", "פלוני", "או", "שורו", "של", "פלוני", "הרי", "זה", "משלם", "על", "פי", "עצמו", "מאי", "לאו", "בתם", "לא", "במועד"]
def paragraph3 : List String := ["אבל", "בתם", "מאי", "אינו", "משלם", "על", "פי", "עצמו", "אדתני", "סיפא", "עבדו", "של", "פלוני", "אינו", "משלם", "ע\"פ", "עצמו", "ניפלוג", "וניתני", "בדידה", "במה", "דברים", "אמורים", "במועד", "אבל", "תם", "אינו", "משלם", "על", "פי", "עצמו", "כולה", "במועד", "קמיירי"]
def paragraph4 : List String := ["ת\"ש", "זה", "הכלל", "כל", "המשלם", "יתר", "על", "מה", "שהזיק", "אינו", "משלם", "ע\"פ", "עצמו", "הא", "פחות", "ממה", "שהזיק", "משלם", "ע\"פ", "עצמו", "לא", "תימא", "הא", "פחות", "ממה", "שהזיק", "אלא", "אימא", "הא", "כמה", "שהזיק", "משלם", "ע\"פ", "עצמו"]
def paragraph5 : List String := ["אבל", "פחות", "מאי", "אינו", "משלם", "ע\"פ", "עצמו", "ליתני", "זה", "הכלל", "כל", "שאינו", "משלם", "כמה", "שהזיק", "אינו", "משלם", "על", "פי", "עצמו", "דמשמע", "פחות", "ומשמע", "יתר", "תיובתא"]
def paragraph6 : List String := ["והלכתא", "פלגא", "ניזקא", "קנסא", "תיובתא", "והלכתא", "אין", "טעמא", "מאי", "איתותב", "משום", "דלא", "קתני", "כמה", "שהזיק", "לא", "פסיקא", "ליה", "כיון", "דאיכא", "חצי", "נזק", "צרורות", "דהלכתא", "גמירי", "לה", "דממונא", "הוא", "משום", "הכי", "לא", "קתני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev payableByAdmission (pebbles : Bool) := pebbles
abbrev halfAmount (damage : Nat) := damage / 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 2).take 9 = ["ר'", "יוסי", "הגלילי", "היא", "דאמר", "תם", "משלם", "חצי", "כופר"] ∧
     (words.drop 68).take 10 = ["כל", "המשלם", "יתר", "על", "מה", "שהזיק", "אינו", "משלם", "ע\"פ", "עצמו"]) ∧
    (0 < n → halfAmount (2*n) < 2*n ∧ ¬ (halfAmount (2*n) > 2*n)) := by
  refine ⟨by decide, ?_⟩
  unfold halfAmount; omega

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 106).take 8 = ["ליתני", "זה", "הכלל", "כל", "שאינו", "משלם", "כמה", "שהזיק"] ∧
     (words.drop 124).take 4 = ["והלכתא", "פלגא", "ניזקא", "קנסא"] ∧
     (words.drop 144).take 8 = ["חצי", "נזק", "צרורות", "דהלכתא", "גמירי", "לה", "דממונא", "הוא"]) ∧
    (halfAmount 10 = 5 ∧ payableByAdmission false = false ∧ payableByAdmission true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfDamagesAndThePebblesException
