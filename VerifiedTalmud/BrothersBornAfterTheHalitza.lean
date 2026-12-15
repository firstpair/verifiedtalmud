import VerifiedTalmud.Catalog
/-! 11a:5–6. The flags mark a brother born later and that the ruling follows Rabbi Yoḥanan. On his view even brothers born later bind her; on the other view only those already born. The flags mark that the brother was born later and that the ruling follows the Rabbis. Then she is not bound to him. Ravina is left unnamed (the catalog does not separate the Ravinas). -/
namespace Talmud.BrothersBornAfterTheHalitza
open Catalog

def paragraph5 : List String := ["רבינא", "סבר", "לה", "כרבי", "יוחנן", "ומתרץ", "לה", "אליבא", "דרבנן", "החולץ", "ליבמתו", "וחזר", "וקדשה", "צריכה", "חליצה", "מן", "האחין", "מאן", "אחין", "אחין", "הנולדים", "כמאן", "כר'", "יוחנן"]
def paragraph6 : List String := ["עמד", "אחד", "מן", "הילודים", "וקדשה", "אין", "לה", "עליו", "כלום", "כמאן", "כרבנן"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsHalitzaFrom (bornLater yochananView : Bool) : Bool := !bornLater || yochananView
abbrev bound (bornLater rabbisView : Bool) : Bool := !(bornLater && rabbisView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["כרבי", "יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["צריכה", "חליצה", "מן", "האחין"]) ∧
    (needsHalitzaFrom true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (b r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 4 = ["אין", "לה", "עליו", "כלום"]) ∧
    (bound b r = false ↔ b = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.BrothersBornAfterTheHalitza
