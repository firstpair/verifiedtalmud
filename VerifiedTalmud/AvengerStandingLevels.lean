import VerifiedTalmud.Catalog
/-! 11b:8. Code a commandment as two, permission as one and liability as zero. A true flag marks the blood avenger. Both are cases of permission in the coding above. -/
namespace Talmud.AvengerStandingLevels
open Catalog

def words : List String := ["כשם", "שהעיר", "קולטת", "כך", "תחומה", "קולט", "רוצח", "שיצא", "חוץ", "לתחום", "ומצאו", "גואל", "הדם", "רבי", "יוסי", "הגלילי", "אומר", "מצוה", "ביד", "גואל", "הדם", "ורשות", "ביד", "כל", "אדם", "רבי", "עקיבא", "אומר", "רשות", "ביד", "גואל", "הדם", "וכל", "אדם", "חייבין", "עליו:"]

abbrev yoseLevel (avenger : Bool) : Nat := if avenger then 2 else 1
abbrev akivaLevel (avenger : Bool) : Nat := if avenger then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 14).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 26).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 8 = ["מצוה", "ביד", "גואל", "הדם", "ורשות", "ביד", "כל", "אדם"] ∧
     (words.drop 28).take 8 = ["רשות", "ביד", "גואל", "הדם", "וכל", "אדם", "חייבין", "עליו:"]) ∧
    (yoseLevel a = akivaLevel a + 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["כשם", "שהעיר", "קולטת", "כך", "תחומה", "קולט"]) ∧
    (akivaLevel true = yoseLevel false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvengerStandingLevels
