import VerifiedTalmud.Catalog
/-! 147a:7. He treats this as ordinary biblical usage. Presence of the verb alone therefore supplies no special inference. With the verb present, only a reading that treats it as exceptional passes this test. The conclusion itself may have another source. -/
namespace Talmud.ZeiraAndTheOrdinaryVerbOfGiving
open Catalog

def words : List String := ["ור'", "זירא", "מאי", "טעמא", "לא", "אמר", "מונתתם", "אורחיה", "דקרא", "הוא"]

abbrev evidence539 (present ordinary : Bool) := present && !ordinary

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["ור'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 2).take 8 = ["מאי", "טעמא", "לא", "אמר", "מונתתם", "אורחיה", "דקרא", "הוא"]) ∧
    (evidence539 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 7).take 3 = ["אורחיה", "דקרא", "הוא"]) ∧
    (evidence539 true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ZeiraAndTheOrdinaryVerbOfGiving
