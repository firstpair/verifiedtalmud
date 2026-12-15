import VerifiedTalmud.Catalog
/-! 3a:3. Names are numbered 0 Sihon, 1 Arad, 2 Canaan; the baraita teaches all three are one king. Sihon describes the man himself, who resembled a foal in the wilderness. With the same numbering, Canaan is not a description of the man but the name of his kingdom. -/
namespace Talmud.SihonAradAndCanaan
open Catalog

def words : List String := ["מי", "דמי", "התם", "כנען", "הכא", "סיחון", "תנא", "הוא", "סיחון", "הוא", "ערד", "הוא", "כנען", "סיחון", "שדומה", "לסייח", "במדבר", "כנען", "על", "שם", "מלכותו", "ומה", "שמו", "ערד", "שמו", "איכא", "דאמרי", "ערד", "שדומה", "לערוד", "במדבר", "כנען", "על", "שם", "מלכותו", "ומה", "שמו", "סיחון", "שמו"]

abbrev namedForHimself (name : Nat) : Bool := name != 2

def inPassage (p : Person) : Bool :=
  if p = «sichon1» then decide ((words.drop 7).take 2 = ["הוא", "סיחון"]) else
  false

theorem textualCase  :
    (inPassage «sichon1» = true ∧
     (words.drop 13).take 4 = ["סיחון", "שדומה", "לסייח", "במדבר"]) ∧
    (namedForHimself 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sichon1» = true ∧
     (words.drop 17).take 4 = ["כנען", "על", "שם", "מלכותו"]) ∧
    (namedForHimself 2 = false ∧ namedForHimself 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SihonAradAndCanaan
