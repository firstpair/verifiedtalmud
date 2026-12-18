import VerifiedTalmud.Catalog
/-! 22a:3–4. For one owner selling both items together, record acquisition of plants and pot in that order. The second input records an independent acquisition by pulling. Treat the plants as land for this purpose. Consider only this mode of possession. Exclude separate acts of acquisition proper to movable property. -/
namespace Talmud.TakingPossessionOfPotAndPlants
open Catalog

def paragraph3 : List String := ["עציץ", "וזרעים", "של", "אחד", "ומכרן", "לאחר", "החזיק", "בזרעים", "קנה", "עציץ", "וזו", "היא", "ששנינו", "נכסים", "שאין", "להם", "אחריות", "נקנין", "עם", "נכסים", "שיש", "להן", "אחריות", "בכסף", "ובשטר", "ובחזקה"]
def paragraph4 : List String := ["החזיק", "בעציץ", "אף", "עציץ", "לא", "קנה", "עד", "שיחזיק", "בזרעים"]

def words : List String := paragraph3 ++ paragraph4
abbrev acquired1338 (plants pulled : Bool) := (plants, plants || pulled)

theorem textualCase (p : Bool) :
    ((words.drop 6).take 4 = ["החזיק", "בזרעים", "קנה", "עציץ"]) ∧
    (acquired1338 true p = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 26).take 9 = ["החזיק", "בעציץ", "אף", "עציץ", "לא", "קנה", "עד", "שיחזיק", "בזרעים"]) ∧
    ((acquired1338 s false).2 = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TakingPossessionOfPotAndPlants
