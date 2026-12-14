import VerifiedTalmud.Catalog
/-! 87a:7. In this historical dispute hold the sum of the other heads fixed. The two totals coincide exactly when the humiliation award is zero. Given a common undisputed amount, subtracting it from the full award isolates the disputed component without truncation. -/
namespace Talmud.JudahCompensationHead
open Catalog

def words : List String := ["החובל", "בעבד", "עברי", "חייב", "בכולן", "חוץ", "מן", "השבת", "בזמן", "שהוא", "שלו", "החובל", "בעבד", "כנעני", "של", "אחרים", "חייב", "בכולן", "רבי", "יהודה", "אומר", "אין", "לעבדים", "בושת"]

def allHeads (other humiliation : Nat) := other + humiliation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 7 = ["החובל", "בעבד", "כנעני", "של", "אחרים", "חייב", "בכולן"] ∧
     (words.drop 18).take 6 = ["רבי", "יהודה", "אומר", "אין", "לעבדים", "בושת"]) ∧
    (allHeads a b = a ↔ b = 0) := by
  refine ⟨by decide, ?_⟩
  unfold allHeads
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 6 = ["רבי", "יהודה", "אומר", "אין", "לעבדים", "בושת"]) ∧
    (allHeads a b - a = b) := by
  refine ⟨by decide, ?_⟩
  unfold allHeads
  omega

end Talmud.JudahCompensationHead
