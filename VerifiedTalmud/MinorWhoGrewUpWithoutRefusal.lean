import VerifiedTalmud.Catalog
/-! 73a:2–3. Code each Amora by whether she needs a bill from the second husband. Rav says she does not, since the first marriage holds. Same coding. Shmuel says she needs a bill of divorce from the second husband. -/
namespace Talmud.MinorWhoGrewUpWithoutRefusal
open Catalog

def paragraph2 : List String := ["הא", "פליגי", "בה", "חדא", "זימנא", "דאתמר", "קטנה", "שלא", "מיאנה", "והגדילה", "עמדה", "ונישאת", "רב", "אמר", "אין", "צריכה", "גט", "משני"]
def paragraph3 : List String := ["ושמואל", "אמר", "צריכה", "גט", "משני"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsSecondGet (p : Person) : Bool := if p = «shmuel-(amora)» then true else false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 3 = ["רב", "אמר", "אין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 6 = ["רב", "אמר", "אין", "צריכה", "גט", "משני"]) ∧
    (needsSecondGet «rav» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 5 = ["ושמואל", "אמר", "צריכה", "גט", "משני"]) ∧
    (needsSecondGet «shmuel-(amora)» = true ∧ needsSecondGet «rav» ≠ needsSecondGet «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorWhoGrewUpWithoutRefusal
