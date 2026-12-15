import VerifiedTalmud.Catalog
/-! 13b:7. Use Rav Pappa’s premises of an existing lien and no public notice. Compare heirs with purchasers only. Treat the lien as necessary in both cases and publicity as an additional condition for collection from buyers. -/
namespace Talmud.AnOralDebtAndUnwarnedPurchasers
open Catalog

def words : List String := ["אמר", "רב", "פפא", "הילכתא", "מלוה", "על", "פה", "גובה", "מן", "היורשין", "ואינו", "גובה", "מן", "הלקוחות", "גובה", "מן", "היורשין", "שיעבודא", "דאורייתא", "ואינו", "גובה", "מן", "הלקוחות", "דלית", "ליה", "קלא:"]

abbrev collect (lien publicNotice purchaser : Bool) := lien && (!purchaser || publicNotice)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 10 = ["מלוה", "על", "פה", "גובה", "מן", "היורשין", "ואינו", "גובה", "מן", "הלקוחות"]) ∧
    (collect true false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 2 = ["שיעבודא", "דאורייתא"] ∧
     (words.drop 23).take 3 = ["דלית", "ליה", "קלא:"]) ∧
    (collect l n false ≠ collect l n true ↔ l = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.AnOralDebtAndUnwarnedPurchasers
