import VerifiedTalmud.Catalog
/-! 32b:1. Pays, no lashes. Money. -/
namespace Talmud.UllaTachatTachat
open Catalog

def words : List String := ["אלא", "עולא", "תחת", "תחת", "גמר", "כתיב", "הכא", "(דברים", "כב,", "כט)", "תחת", "אשר", "ענה", "וכתיב", "התם", "(שמות", "כא,", "כד)", "עין", "תחת", "עין", "מה", "התם", "ממונא", "משלם", "מילקא", "לא", "לקי", "אף", "כל", "היכא", "דאיכא", "ממונא", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי"]

abbrev lashes5611 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 21).take 7 = ["מה", "התם", "ממונא", "משלם", "מילקא", "לא", "לקי"]) ∧
    (lashes5611 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 28).take 7 = ["אף", "כל", "היכא", "דאיכא", "ממונא", "ומלקות", "ממונא"]) ∧
    (lashes5611 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllaTachatTachat
