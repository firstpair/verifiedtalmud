import VerifiedTalmud.Catalog
/-! 51b:12. The first flag marks reducing the lethal fumes and the second bringing the damage closer. Rabba first says widening reduced the fumes, so he is not liable. On the contrary, widening brought the damage closer: once that counts, he is liable even though the fumes were reduced. -/
namespace Talmud.WideningThePit
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "שיזבי", "מרבה", "הרחיבה", "מהו", "א\"ל", "הרי", "מיעט", "הבלא", "א\"ל", "אדרבה", "הרי", "קירב", "הזיקא"]

abbrev widenLiable (reducesFumes bringsCloser : Bool) := !reducesFumes || bringsCloser

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 2).take 2 = ["רב", "שיזבי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["מרבה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 3 = ["הרי", "מיעט", "הבלא"]) ∧
    (widenLiable true false = false ∧ widenLiable false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 4 = ["אדרבה", "הרי", "קירב", "הזיקא"]) ∧
    (widenLiable r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WideningThePit
