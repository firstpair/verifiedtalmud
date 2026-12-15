import VerifiedTalmud.Catalog
/-! 42b:9–10. The flags mark that the area is an enclosed pen or stable and that one follows Rabban Gamliel and Rabbi Elazar ben Azarya. They let him walk the whole of it, not decreeing on account of an open field. Rabban Gamliel is taken to be the Yavneh patriarch. The flags mark that walking was not restricted and that a decree on carrying on account of walking is more remote. Since they did not decree walking on account of walking, they surely would not decree carrying on account of walking. -/
namespace Talmud.GamlielWalksTheWholePen
open Catalog

def paragraph9 : List String := ["מאי", "לאו", "רבן", "גמליאל", "ורבי", "אלעזר", "בן", "עזריה", "דאמרו", "מהלך", "את", "כולה", "דלא", "גזרי", "הילוך", "דיר", "וסהר", "אטו", "הילוך", "בבקעה"]
def paragraph10 : List String := ["ומדהילוך", "אטו", "הילוך", "לא", "גזרי", "טלטול", "אטו", "הילוך", "לא", "גזרי"]

def words : List String := paragraph9 ++ paragraph10
abbrev walksWhole (enclosedPen followsGamliel : Bool) : Bool := enclosedPen && followsGamliel
abbrev carryingAllowed (walkingAllowed lighterDecree : Bool) : Bool := walkingAllowed && lighterDecree

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 3).take 1 = ["גמליאל"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 7).take 1 = ["עזריה"]) else
  false

theorem textualCase (p g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 8).take 4 = ["דאמרו", "מהלך", "את", "כולה"]) ∧
    (walksWhole p g = true ↔ p = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (w l : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 20).take 10 = ["ומדהילוך", "אטו", "הילוך", "לא", "גזרי", "טלטול", "אטו", "הילוך", "לא", "גזרי"]) ∧
    (carryingAllowed w l = true ↔ w = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.GamlielWalksTheWholePen
