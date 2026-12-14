import VerifiedTalmud.Catalog
/-! 48b:6. The flags record from whom the heir inherits. Rava objects to Rami bar Ḥama’s distinction. The oath is that the deceased left no instruction. The model covers only the two relations mentioned. -/
namespace Talmud.BrotherLikeFather
open Catalog

def words : List String := ["ההוא", "דשכיב", "ושבק", "אחא", "סבר", "רמי", "בר", "חמא", "למימר", "הא", "נמי", "דלא", "לוסיף", "עלה", "הוא", "אמר", "ליה", "רבא", "מה", "לי", "שלא", "פקדני", "אבא", "ומה", "לי", "שלא", "פקדני", "אחי"]

abbrev heirOath (fromFather fromBrother : Bool) := fromFather || fromBrother

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 5).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 17).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 10 = ["מה", "לי", "שלא", "פקדני", "אבא", "ומה", "לי", "שלא", "פקדני", "אחי"]) ∧
    (heirOath true false = heirOath false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["ההוא", "דשכיב", "ושבק", "אחא"]) ∧
    (heirOath a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BrotherLikeFather
