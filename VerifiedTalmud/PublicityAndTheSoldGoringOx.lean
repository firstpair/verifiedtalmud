import VerifiedTalmud.Catalog
/-! 33b:4–5. Fix prior designation for repayment and subsequent sale. Use the publicity assumed for a slave and absent for an ordinary ox. Limit the publicity model to the cases in the answer and assume the goring is publicly known. -/
namespace Talmud.PublicityAndTheSoldGoringOx
open Catalog

def paragraph4 : List String := ["והאמר", "רבא", "עשה", "עבדו", "אפותיקי", "ומכרו", "ב\"ח", "גובה", "הימנו", "שורו", "אפותיקי", "ומכרו", "אין", "ב\"ח", "גובה", "הימנו"]
def paragraph5 : List String := ["עבד", "מ\"ט", "משום", "דאית", "ליה", "קלא", "האי", "נמי", "כיון", "דנגח", "קלא", "אית", "ליה", "דתורא", "נגחנא", "קרו", "ליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev collect (slave goringOx : Bool) := slave || goringOx

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["והאמר", "רבא", "עשה", "עבדו", "אפותיקי", "ומכרו", "ב\"ח", "גובה", "הימנו"] ∧
     (words.drop 9).take 7 = ["שורו", "אפותיקי", "ומכרו", "אין", "ב\"ח", "גובה", "הימנו"]) ∧
    (collect true false = true ∧ collect false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["משום", "דאית", "ליה", "קלא"] ∧
     (words.drop 22).take 7 = ["האי", "נמי", "כיון", "דנגח", "קלא", "אית", "ליה"]) ∧
    (collect false g = collect true false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PublicityAndTheSoldGoringOx
