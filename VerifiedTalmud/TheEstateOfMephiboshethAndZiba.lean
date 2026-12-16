import VerifiedTalmud.Catalog
/-! 56b:1. The first share is Mephibosheth’s and the second Ziba’s. Measure an evenly divisible estate in units of twice the half share. He offers Ziba everything upon the king’s safe return. This compares his words with the division without asserting an executed transfer. -/
namespace Talmud.TheEstateOfMephiboshethAndZiba
open Catalog

def words : List String := ["עבדך", "וירגל", "בעבדך", "אל", "אדוני", "המלך", "ואדוני", "המלך", "כמלאך", "האלהים", "ועשה", "הטוב", "בעיניך", "ויאמר", "לו", "המלך", "למה", "תדבר", "עוד", "דבריך", "אמרתי", "אתה", "וציבא", "תחלקו", "את", "השדה", "ויאמר", "מפיבשת", "אל", "המלך", "גם", "את", "הכל", "יקח", "אחרי", "אשר", "בא", "אדוני", "המלך", "בשלום", "אל", "ביתו", "אמר", "לו", "אני", "אמרתי", "מתי", "תבא", "בשלום", "ואתה", "עושה", "לי", "כך", "לא", "עליך", "יש", "לי", "תרעומות", "אלא", "על", "מי", "שהביאך", "בשלום"]

abbrev shares472 (allToZiba : Bool) (half : Nat) := if allToZiba then (0,2*half) else (half,half)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 13).take 3 = ["ויאמר", "לו", "המלך"]) else
  if p = «tsiva» then decide ((words.drop 22).take 1 = ["וציבא"]) else
  if p = «mefiboshet» then decide ((words.drop 27).take 1 = ["מפיבשת"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «tsiva» = true ∧
     inPassage «mefiboshet» = true ∧
     (words.drop 13).take 3 = ["ויאמר", "לו", "המלך"] ∧
     (words.drop 21).take 5 = ["אתה", "וציבא", "תחלקו", "את", "השדה"]) ∧
    ((shares472 false h).1 + (shares472 false h).2 = 2*h) := by
  refine ⟨by decide, ?_⟩
  simp [shares472]; omega

theorem consequence (h : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «tsiva» = true ∧
     inPassage «mefiboshet» = true ∧
     (words.drop 26).take 8 = ["ויאמר", "מפיבשת", "אל", "המלך", "גם", "את", "הכל", "יקח"] ∧
     (words.drop 34).take 8 = ["אחרי", "אשר", "בא", "אדוני", "המלך", "בשלום", "אל", "ביתו"]) ∧
    ((shares472 true h).2 = (shares472 false h).2 + h ∧ (shares472 true h).1 = 0) := by
  refine ⟨by decide, ?_⟩
  simp [shares472] <;> omega

end Talmud.TheEstateOfMephiboshethAndZiba
