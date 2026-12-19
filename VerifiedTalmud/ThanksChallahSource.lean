import VerifiedTalmud.Catalog
/-! 38a:16. Asked. A verse. -/
namespace Talmud.ThanksChallahSource
open Catalog

def words : List String := ["חלת", "תודה", "ורקיקי", "נזיר", "וכו':", "מנה\"מ", "אמר", "רבה", "דאמר", "קרא"]

abbrev source4525 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["חלת", "תודה", "ורקיקי", "נזיר"]) ∧
    (source4525 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 5 = ["מנה\"מ", "אמר", "רבה", "דאמר", "קרא"]) ∧
    (source4525 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksChallahSource
