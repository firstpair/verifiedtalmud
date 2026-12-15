import VerifiedTalmud.Catalog
/-! 10b:6–7. Zeira’s proposed answer interprets the result as consecration for value. Test this as a possible reading of the evidence. Introduce the disputed power of monetary sanctity as an independent premise. Its truth remains open here. -/
namespace Talmud.FetalConsecrationAndValueAlone
open Catalog

def paragraph6 : List String := ["יתיב", "ר'", "זירא", "וקאמר", "להא", "שמעתא", "איתיביה", "ר'", "ירמיה", "לרבי", "זירא", "כיצד", "מערימין", "על", "הבכור", "המבכרת", "שהיתה", "מעוברת", "אומר", "מה", "שבמעיה", "של", "זו", "עולה", "ילדה", "זכר", "הרי", "זו", "עולה", "אלמא", "קדוש", "עובר"]
def paragraph7 : List String := ["אמר", "ליה", "כי", "מתניא", "ההיא", "בקדושת", "דמים", "מי", "אלימא", "קדושת", "דמים", "דקא", "מפקעא", "ליה", "מן", "הבכורה"]

def words : List String := paragraph6 ++ paragraph7
abbrev consecrated (intrinsic monetary : Bool) := intrinsic || monetary

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["לרבי", "זירא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 5 = ["איתיביה", "ר'", "ירמיה", "לרבי", "זירא"] ∧
     (words.drop 24).take 8 = ["ילדה", "זכר", "הרי", "זו", "עולה", "אלמא", "קדוש", "עובר"] ∧
     (words.drop 34).take 5 = ["כי", "מתניא", "ההיא", "בקדושת", "דמים"]) ∧
    (∃ m : Bool, consecrated false m = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (displaces : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 39).take 9 = ["מי", "אלימא", "קדושת", "דמים", "דקא", "מפקעא", "ליה", "מן", "הבכורה"]) ∧
    ((consecrated false true && displaces) = true ↔ displaces = true) := by
  refine ⟨by decide, ?_⟩
  cases displaces <;> decide

end Talmud.FetalConsecrationAndValueAlone
