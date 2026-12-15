import VerifiedTalmud.Catalog
/-! 39b:1–2. The flags mark that the ruling follows Rabbi Yosei bar Ḥanina and that the orphans have grown up. Rabbi Yosei bar Ḥanina says damages are collected from the steward’s superior property, who then recovers from the orphans once they grow up. Appointing stewards so damages can be collected from the innocuous ox’s body is the subject of a tannaitic dispute; under the opposing view no steward pays. The flags are those of the first theorem. -/
namespace Talmud.StewardsForTheOxOfOrphans
open Catalog

def paragraph1 : List String := ["ממנעי", "ולא", "עבדי", "רבי", "יוסי", "בר", "חנינא", "אמר", "מעליית", "אפוטרופוס", "וחוזרין", "ונפרעין", "מן", "היתומים", "לכי", "גדלי"]
def paragraph2 : List String := ["ומעמידים", "להן", "אפוטרופין", "לתם", "לגבות", "מגופו", "תנאי", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev stewardOutOfPocket (yoseView orphansGrown : Bool) : Bool := yoseView && !orphansGrown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 7 = ["רבי", "יוסי", "בר", "חנינא", "אמר", "מעליית", "אפוטרופוס"]) ∧
    (stewardOutOfPocket true false = true ∧ stewardOutOfPocket true true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 8 = ["ומעמידים", "להן", "אפוטרופין", "לתם", "לגבות", "מגופו", "תנאי", "היא"]) ∧
    (stewardOutOfPocket false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.StewardsForTheOxOfOrphans
