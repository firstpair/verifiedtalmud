import VerifiedTalmud.Catalog
/-! 58a:12–13. About a stain on her body shaped like a bracelet, a straight line, a series of drops or across the width of her thigh: four shapes. A stain on her flesh in doubt is impure; the flags mark a stain on her flesh and doubt. The Gemara deflects: it may refer to a strap-like stain. -/
namespace Talmud.StainShapedLikeABracelet
open Catalog

def paragraph12 : List String := ["בעי", "רבי", "ירמיה", "כשיר", "מהו", "כשורה", "מהו", "טיפין", "טיפין", "מהו", "לרוחב", "ירכה", "מהו"]
def paragraph13 : List String := ["ת\"ש", "על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא", "על", "בשרה", "מאי", "לאו", "כי", "האי", "גוונא", "לא", "דלמא", "דעביד", "כרצועה"]

def words : List String := paragraph12 ++ paragraph13
abbrev shapes : List String := ["bracelet", "line", "drops", "width of the thigh"]
abbrev impureStain (onFlesh doubtful : Bool) : Bool := onFlesh && doubtful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 4 = ["כשיר", "מהו", "כשורה", "מהו"]) ∧
    (shapes.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 7 = ["על", "בשרה", "ספק", "טמא", "ספק", "טהור", "טמא"]) ∧
    (impureStain true true = true ∧ impureStain false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.StainShapedLikeABracelet
