import VerifiedTalmud.Catalog
/-! 34b:1–2. The flags mark an innocuous ox and poor guarding. Following the English reading of the cited mishna, an innocuous ox makes the bailee liable and a forewarned ox does not. The flags mark the matter of guarding and the matter of payment. The stringency was heard only for guarding, where verses are written, not for payment. -/
namespace Talmud.InnocuousStricterForGuarding
open Catalog

def paragraph1 : List String := ["תם", "חמור", "ממועד"]
def paragraph2 : List String := ["וכי", "תימא", "הכי", "נמי", "כדתנן", "ר'", "יהודה", "אומר", "תם", "חייב", "ומועד", "פטור", "אימר", "דשמעת", "ליה", "לרבי", "יהודה", "לענין", "שמירה", "דכתיבי", "קראי", "לענין", "תשלומין", "מי", "שמעת", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev baileeLiable (innocuous guardedPoorly : Bool) : Bool := innocuous && guardedPoorly
abbrev heardStricter (guarding payment : Bool) : Bool := guarding && !payment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["לרבי", "יהודה", "לענין"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["תם", "חמור", "ממועד"] ∧
     (words.drop 11).take 4 = ["תם", "חייב", "ומועד", "פטור"]) ∧
    (baileeLiable true true = true ∧ baileeLiable false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 9 = ["לענין", "שמירה", "דכתיבי", "קראי", "לענין", "תשלומין", "מי", "שמעת", "ליה"]) ∧
    (heardStricter true false = true ∧ heardStricter g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.InnocuousStricterForGuarding
