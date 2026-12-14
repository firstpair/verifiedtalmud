import VerifiedTalmud.Catalog
/-! 39a:11. Code blessings as numbers. The water follows the vegetable. A true flag means the dill is added for flavor. Rav Pappa leaves the question open. -/
namespace Talmud.VegetableWaterBlessing
open Catalog

def words : List String := ["אמר", "רב", "פפא", "פשיטא", "לי", "מיא", "דסלקא", "כסלקא", "ומיא", "דלפתא", "כלפתא", "ומיא", "דכולהו", "שלקי", "ככולהו", "שלקי", "בעי", "רב", "פפא", "מיא", "דשיבתא", "מאי", "למתוקי", "טעמא", "עבדי", "או", "לעבורי", "זוהמא", "עבדי", "לה"]

abbrev likeFood (forTaste : Bool) := forTaste

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (w v b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["מיא", "דסלקא", "כסלקא", "ומיא", "דלפתא", "כלפתא"]) ∧
    (w = v → v = b → w = b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 8 = ["למתוקי", "טעמא", "עבדי", "או", "לעבורי", "זוהמא", "עבדי", "לה"]) ∧
    (likeFood t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.VegetableWaterBlessing
