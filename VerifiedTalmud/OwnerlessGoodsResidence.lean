import VerifiedTalmud.Catalog
/-! 47b:7. A true flag means the objects have an owner. This is the limitation the passage proposes and goes on to examine. The model distinguishes objects by ownership alone. -/
namespace Talmud.OwnerlessGoodsResidence
open Catalog

def words : List String := ["אלא", "אליבא", "דר'", "יוחנן", "בן", "נורי", "וקמ\"ל", "אימר", "דאמר", "ר'", "יוחנן", "בן", "נורי", "קונין", "שביתה", "הני", "מילי", "חפצי", "הפקר", "דלית", "להו", "בעלים", "אבל", "חפצי", "הנכרי", "דאית", "להו", "בעלים", "לא"]

abbrev acquires (owned : Bool) := !owned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 3).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 15).take 7 = ["הני", "מילי", "חפצי", "הפקר", "דלית", "להו", "בעלים"]) ∧
    (acquires o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 22).take 7 = ["אבל", "חפצי", "הנכרי", "דאית", "להו", "בעלים", "לא"]) ∧
    (acquires a = acquires b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OwnerlessGoodsResidence
