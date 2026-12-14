import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37b:15–16. Record only the named speaker of the gloss. Code a vetch seed that moves in and out as true and one that stays in place as false. The question has content only if the two can differ. -/
namespace Talmud.VetchSizedBlemish
open Catalog

def paragraph15 : List String := ["מאי", "כרשינה", "אמר", "רב", "שרביא", "הינדא"]
def paragraph16 : List String := ["בעא", "מיניה", "רב", "הושעיא", "מרב", "הונא", "רבה", "כרשינה", "הנכנסת", "ויוצאה", "או", "כרשינה", "העומדת", "אמר", "לו", "זו", "לא", "שמעתי", "כיוצא", "בה", "שמעתי"]

def words : List String := paragraph15 ++ paragraph16
abbrev glossedBy (p : Person) : Bool := decide (p = «rav-sherevya»)
abbrev sameMeasure (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rav-sherevya» then decide ((words.drop 4).take 1 = ["שרביא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 9).take 1 = ["הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-sherevya» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 0).take 6 = ["מאי", "כרשינה", "אמר", "רב", "שרביא", "הינדא"]) ∧
    (glossedBy «rav-sherevya» = true ∧ ∀ p : Person, glossedBy p = true → p = «rav-sherevya») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

theorem consequence (a b : Bool) :
    (inPassage «rav-sherevya» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 13).take 6 = ["כרשינה", "הנכנסת", "ויוצאה", "או", "כרשינה", "העומדת"]) ∧
    (sameMeasure a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VetchSizedBlemish
