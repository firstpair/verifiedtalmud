import VerifiedTalmud.Catalog
/-! 53a:2–3. Flags: death by fumes, death by impact, and Shmuel’s view. Rav limits the liability to fumes. He is liable for fumes and all the more for impact, whichever way the animal fell. -/
namespace Talmud.PitFumesAndImpact
open Catalog

def paragraph2 : List String := ["רב", "לטעמיה", "דאמר", "רב", "בור", "שחייבה", "עליו", "תורה", "להבלו", "ולא", "לחבטו"]
def paragraph3 : List String := ["ושמואל", "אמר", "בבור", "בין", "מלפניו", "בין", "מלאחריו", "חייב"]

def words : List String := paragraph2 ++ paragraph3
abbrev liablePit (fumes impact shmuelView : Bool) := fumes || (impact && shmuelView)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 3 = ["דאמר", "רב", "בור"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 3 = ["ושמואל", "אמר", "בבור"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 3 = ["להבלו", "ולא", "לחבטו"]) ∧
    (liablePit false i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 5 = ["בין", "מלפניו", "בין", "מלאחריו", "חייב"]) ∧
    (liablePit f true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PitFumesAndImpact
