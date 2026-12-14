import VerifiedTalmud.Catalog
/-! 25a:4–5. The first flag records a basket with produce beside it, the second that some produce remains inside. Flax clings to the jug and shows it was in it. Only when nothing remains in the basket. -/
namespace Talmud.BasketAndProduceFound
open Catalog

def paragraph4 : List String := ["אמר", "רב", "זביד", "לא", "קשיא", "הא", "בכובא", "וכיתנא", "הא", "בצנא", "ופירי"]
def paragraph5 : List String := ["רב", "פפא", "אמר", "הא", "והא", "בצנא", "ופירי", "ולא", "קשיא", "הא", "דאשתייר", "בה", "מידי", "הא", "דלא", "אשתייר", "בה", "מידי"]

def words : List String := paragraph4 ++ paragraph5
abbrev finderKeeps (basketAndProduce somethingRemains : Bool) := basketAndProduce && !somethingRemains

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 4 = ["אמר", "רב", "זביד", "לא"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 4 = ["רב", "פפא", "אמר", "הא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["הא", "בכובא", "וכיתנא", "הא", "בצנא", "ופירי"]) ∧
    (finderKeeps false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 20).take 9 = ["הא", "דאשתייר", "בה", "מידי", "הא", "דלא", "אשתייר", "בה", "מידי"]) ∧
    (finderKeeps true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BasketAndProduceFound
