import VerifiedTalmud.Catalog
/-! 88b:4–5. The area is in square cubits: four cubits by four is sixteen. The mishna lets the courtyard and the portico combine for the four cubits; with ten and six square cubits the illustrative sum reaches sixteen. The flag marks a portico running along the whole courtyard. Rabbi Zeira explains that, for Rabba, the mishna speaks of such a portico, so they combine only then. -/
namespace Talmud.PorticoAlongTheCourtyard
open Catalog

def paragraph4 : List String := ["תנן", "חצר", "ואכסדרה", "מצטרפין", "לד'", "אמות", "בשלמא", "לרבי", "זירא", "ניחא", "אלא", "לרבה", "קשיא"]
def paragraph5 : List String := ["תרגמא", "רבי", "זירא", "אליבא", "דרבה", "באכסדרה", "מהלכת", "על", "פני", "כל", "החצר", "כולה"]

def words : List String := paragraph4 ++ paragraph5
abbrev pourPermitted (area : Nat) : Bool := decide (16 ≤ area)
abbrev rabbaCombines (alongWholeCourtyard : Bool) (area : Nat) : Bool := alongWholeCourtyard && decide (16 ≤ area)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 7).take 2 = ["לרבי", "זירא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["לרבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 3 = ["חצר", "ואכסדרה", "מצטרפין"]) ∧
    (pourPermitted (10 + 6) = true ∧ pourPermitted 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 7 = ["באכסדרה", "מהלכת", "על", "פני", "כל", "החצר", "כולה"]) ∧
    (rabbaCombines true 16 = true ∧ rabbaCombines false 16 = false ∧ rabbaCombines true 15 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PorticoAlongTheCourtyard
