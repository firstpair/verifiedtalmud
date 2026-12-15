import VerifiedTalmud.Catalog
/-! 14a:10–11. The flags mark the logs themselves and their sawdust. One is liable for the logs, not for the sawdust. The flags mark that the building is finished and that wages are due. Shmuel: build with unconsecrated material and consecrate only afterwards. -/
namespace Talmud.BuildWithUnconsecratedMaterials
open Catalog

def paragraph10 : List String := ["מתני׳", "הגזברים", "שלקחו", "עצים", "מועלין", "בעצים", "ואין", "מועלין", "לא", "בשיפויי", "ולא", "בנבייה"]
def paragraph11 : List String := ["גמ׳", "אמר", "שמואל", "בונין", "בחול", "ואח\"כ", "מקדישין"]

def words : List String := paragraph10 ++ paragraph11
abbrev misuse (logs sawdust : Bool) : Bool := logs && !sawdust
abbrev consecrateNow (buildingDone wagesDue : Bool) : Bool := buildingDone && wagesDue

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["מועלין", "בעצים", "ואין", "מועלין", "לא", "בשיפויי"]) ∧
    (misuse true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 2 = ["בונין", "בחול"]) ∧
    (consecrateNow false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BuildWithUnconsecratedMaterials
