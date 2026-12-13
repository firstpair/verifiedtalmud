import VerifiedTalmud.Catalog
/-! 121a:2. Search for Rav Sheshet by Rabbi Yosei bar Natan. A failed visit leaves open the outcome in another city. -/
namespace Talmud.NehardeaThenMehoza
open Catalog

def words : List String := ["ר'", "יוסי", "בר", "נתן", "גמיר", "לה", "להא", "מתניתא", "ולא", "ידע", "ליה", "לפרושה", "אזל", "בתריה", "דרב", "ששת", "לנהרדעא", "ולא", "אשכחיה", "אזל", "בתריה", "למחוזא", "אשכחיה", "אמר", "ליה", "מאי", "מועדי", "ה'", "נאמרו", "שבת", "בראשית", "לא", "נאמרה"]

inductive City where | nehardea | mehoza deriving DecidableEq
def found (p : Person) (c : City) := decide (p = «rav-sheshet» ∧ c = .mehoza)
def firstSuccess (cs : List City) := cs.find? (found «rav-sheshet»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-natan» then decide ((words.drop 0).take 4 = ["ר'", "יוסי", "בר", "נתן"]) else
  if p = «rav-sheshet» then decide ((words.drop 14).take 2 = ["דרב", "ששת"]) else
  false

theorem firstStop  :
    (inPassage «rabbi-yose-b-natan» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 16).take 3 = ["לנהרדעא", "ולא", "אשכחיה"] ∧
     (words.drop 21).take 2 = ["למחוזא", "אשכחיה"]) ∧
    (firstSuccess [.nehardea] = none ∧ firstSuccess [.nehardea, .mehoza] = some .mehoza) := by
  refine ⟨by decide, ?_⟩
  decide

theorem anyDelay (n : Nat) :
    (inPassage «rabbi-yose-b-natan» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 7 = ["אזל", "בתריה", "דרב", "ששת", "לנהרדעא", "ולא", "אשכחיה"]) ∧
    (firstSuccess (List.replicate n .nehardea ++ [.mehoza]) = some .mehoza) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact ih

end Talmud.NehardeaThenMehoza
