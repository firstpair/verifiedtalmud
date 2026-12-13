import VerifiedTalmud.Catalog
/-! 38a:9–10. Holding the remaining conditions fixed, distinguish a prior betrothal followed by divorce from no prior betrothal. Only the former separates the two answers. Among the two positions, agreement across both histories identifies Akiva. The recipient of the payment is separately specified in the quotation. -/
namespace Talmud.AkivaAndYoseOnPriorBetrothal
open Catalog

def paragraph9 : List String := ["אמר", "לך", "ר\"ע", "האי", "לא", "אורשה", "מיבעי", "ליה", "לכדתניא", "אשר", "לא", "אורשה", "פרט", "לנערה", "שנתארסה", "ונתגרשה", "שאין", "לה", "קנס", "דברי", "ר'", "יוסי", "הגלילי", "ר\"ע", "אומר", "יש", "לה", "קנס", "וקנסה", "לאביה", "והדין", "נותן", "הואיל", "ואביה", "זכאי", "בכסף", "קידושיה", "ואביה", "זכאי", "בכסף", "קנסה", "מה", "כסף", "קידושיה", "אע\"פ", "שנתארסה", "ונתגרשה", "לאביה", "אף", "כסף", "קנסה", "אע\"פ", "שנתארסה", "ונתגרשה", "לאביה"]
def paragraph10 : List String := ["א\"כ", "מה", "ת\"ל", "אשר", "לא", "אורשה", "מופנה", "להקיש", "לו", "ולדון", "הימנו", "ג\"ש", "נאמר", "כאן", "אשר", "לא", "אורשה", "ונאמר", "להלן", "(שמות", "כב,", "טו)", "אשר", "לא", "אורשה", "מה", "כאן", "נ'", "אף", "להלן", "נ'", "ומה", "להלן", "שקלים", "אף", "כאן", "שקלים"]

def words : List String := paragraph9 ++ paragraph10
def award (speaker : Person) (previous : Bool) : Bool := if speaker = «rabbi-yose-hagelili» then !previous else speaker == «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 21).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 14).take 5 = ["שנתארסה", "ונתגרשה", "שאין", "לה", "קנס"] ∧
     (words.drop 23).take 7 = ["ר\"ע", "אומר", "יש", "לה", "קנס", "וקנסה", "לאביה"]) ∧
    (award «rabbi-akiva» p ≠ award «rabbi-yose-hagelili» p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 41).take 3 = ["מה", "כסף", "קידושיה"] ∧
     (words.drop 48).take 3 = ["אף", "כסף", "קנסה"] ∧
     (words.drop 29).take 1 = ["לאביה"]) ∧
    (p = «rabbi-akiva» ∨ p = «rabbi-yose-hagelili» → (award p true = award p false ↔ p = «rabbi-akiva»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.AkivaAndYoseOnPriorBetrothal
