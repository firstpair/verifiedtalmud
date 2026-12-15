import VerifiedTalmud.Catalog
/-! 6a:4–5. Rava says it is exempt even though the owner could dismiss the collector. The first flag marks an item that generates publicity (an animal), the second the owner’s ability to dismiss the collector. An animal generates publicity and dough does not, so tax dough is obligated even though the owner could not dismiss the collector. -/
namespace Talmud.TaxAnimalAndTaxDough
open Catalog

def paragraph4 : List String := ["איכא", "דאמרי", "אמר", "רבא", "בהמת", "ארנונא", "פטורה", "מן", "הבכורה", "ואע\"ג", "דמצי", "מסלק", "ליה", "עיסת", "ארנונא", "חייבת", "בחלה", "ואע\"ג", "דלא", "מצי", "מסלק", "ליה"]
def paragraph5 : List String := ["מאי", "טעמא", "בהמה", "אית", "לה", "קלא", "עיסה", "לית", "לה", "קלא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev exempt (publicity canDismiss : Bool) : Bool := publicity

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["בהמת", "ארנונא", "פטורה", "מן", "הבכורה"]) ∧
    (exempt true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 24).take 7 = ["בהמה", "אית", "לה", "קלא", "עיסה", "לית", "לה"]) ∧
    (exempt false false = false ∧ exempt false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TaxAnimalAndTaxDough
