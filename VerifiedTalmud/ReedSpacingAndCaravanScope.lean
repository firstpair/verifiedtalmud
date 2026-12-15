import VerifiedTalmud.Catalog
/-! 16b:10–11. Use the largest of the adjacent gaps with the caravan condition satisfied. The Sages treat the caravan as a common example. Keep the same spacing rule. -/
namespace Talmud.ReedSpacingAndCaravanScope
open Catalog

def paragraph10 : List String := ["מקיפין", "בקנים", "ובלבד", "שלא", "יהא", "בין", "קנה", "לחבירו", "שלשה", "טפחים"]
def paragraph11 : List String := ["בשיירא", "דברו", "דברי", "ר'", "יהודה", "וחכמים", "אומרים", "לא", "דברו", "בשיירא", "אלא", "בהווה"]

def words : List String := paragraph10 ++ paragraph11
abbrev reedFence (gap : Nat) (caravan restrictScope : Bool) := gap < 3 ∧ (caravan = true ∨ restrictScope = false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 10 = ["מקיפין", "בקנים", "ובלבד", "שלא", "יהא", "בין", "קנה", "לחבירו", "שלשה", "טפחים"]) ∧
    (reedFence g true true ∧ ¬ reedFence (g+1) true true ↔ g = 2) := by
  refine ⟨by decide, ?_⟩
  simp [reedFence] <;> omega

theorem consequence (g : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 12 = ["בשיירא", "דברו", "דברי", "ר'", "יהודה", "וחכמים", "אומרים", "לא", "דברו", "בשיירא", "אלא", "בהווה"]) ∧
    (reedFence g false false ∧ ¬ reedFence g false true ↔ g < 3) := by
  refine ⟨by decide, ?_⟩
  simp [reedFence]

end Talmud.ReedSpacingAndCaravanScope
