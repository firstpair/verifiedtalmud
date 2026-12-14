import VerifiedTalmud.Catalog
/-! 40b:12. The flags mark roasted grain rather than raw flour and a place where servants are found. Without servants, roasted grain is permitted. Where servants are common they may use raw flour, so nothing is permitted there. Another version says Rava himself mashed roasted grain into the pot. -/
namespace Talmud.RoastedGrainWhereServantsAre
open Catalog

def words : List String := ["רב", "פפי", "שרי", "ליה", "לבורדיקי", "דבי", "ריש", "גלותא", "לממחה", "קדירה", "בחסיסי", "אמר", "רבא", "איכא", "דשרי", "כי", "האי", "מילתא", "בדוכתא", "דשכיחי", "עבדי", "א\"ד", "רבא", "גופא", "מחי", "לה", "קידרא", "בחסיסי:"]

abbrev permits (roastedGrain servantsAround : Bool) := roastedGrain && !servantsAround

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 0).take 3 = ["רב", "פפי", "שרי"]) else
  if p = «rava» then decide ((words.drop 11).take 3 = ["אמר", "רבא", "איכא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 11 = ["רב", "פפי", "שרי", "ליה", "לבורדיקי", "דבי", "ריש", "גלותא", "לממחה", "קדירה", "בחסיסי"]) ∧
    (permits r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 8 = ["איכא", "דשרי", "כי", "האי", "מילתא", "בדוכתא", "דשכיחי", "עבדי"]) ∧
    (permits r true = false ∧ permits true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RoastedGrainWhereServantsAre
