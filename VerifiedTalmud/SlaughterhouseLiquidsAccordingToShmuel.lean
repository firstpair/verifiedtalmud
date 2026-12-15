import VerifiedTalmud.Catalog
/-! 16a:8. The impurity of the liquids themselves is by Torah law, so liquids that touched impurity are impure even in the Temple slaughterhouse. The first flag is that they are slaughterhouse liquids; the second that they touched impurity. Their power to impart impurity to other items is rabbinic, and the Rabbis did not decree it for the liquids of the slaughterhouse; other liquids that touched impurity do impart it. -/
namespace Talmud.SlaughterhouseLiquidsAccordingToShmuel
open Catalog

def words : List String := ["ושמואל", "אמר", "דכן", "מלטמא", "טומאת", "אחרים", "אבל", "טומאת", "עצמן", "יש", "להן", "קסבר", "טומאת", "משקין", "עצמן", "דאורייתא", "לטמא", "אחרים", "דרבנן", "וכי", "גזור", "רבנן", "במשקין", "דעלמא", "במשקי", "בית", "מטבחיא", "לא", "גזור", "וכי", "לא", "גזור", "רבנן", "לטמויי", "אחרים", "אבל", "טומאת", "עצמן", "יש", "להן"]

abbrev selfImpure (slaughterhouse contact : Bool) : Bool := contact || (slaughterhouse && false)
abbrev transmits (slaughterhouse contact : Bool) : Bool := contact && !slaughterhouse

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 4 = ["טומאת", "משקין", "עצמן", "דאורייתא"]) ∧
    (selfImpure s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 5 = ["במשקי", "בית", "מטבחיא", "לא", "גזור"]) ∧
    (transmits true c = false ∧ transmits false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SlaughterhouseLiquidsAccordingToShmuel
