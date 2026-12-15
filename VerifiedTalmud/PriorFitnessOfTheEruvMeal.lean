import VerifiedTalmud.Catalog
/-! 30b:1–4. Compare fitness for another eater with personal fitness before nightfall. The latter fails for the nazirite’s wine and the Israelite’s teruma. Model the additional necessary relocation condition alone, including all personal utensils. -/
namespace Talmud.PriorFitnessOfTheEruvMeal
open Catalog

def paragraph1 : List String := ["שמערבין", "לגדול", "ביום", "הכפורים"]
def paragraph2 : List String := ["אמרו", "להן", "אבל", "אמרו", "להן", "כשם", "שמערבין", "לגדול", "ביום", "הכפורים", "כן", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה"]
def paragraph3 : List String := ["ובית", "שמאי", "התם", "איכא", "סעודה", "הראויה", "מבעוד", "יום", "הכא", "ליכא", "סעודה", "הראויה", "מבעוד", "יום"]
def paragraph4 : List String := ["כמאן", "דלא", "כחנניה", "דתניא", "חנניה", "אומר", "כל", "עצמן", "של", "בית", "שמאי", "לא", "היו", "מודים", "בעירוב", "עד", "שיוציא", "מטתו", "וכל", "כלי", "תשמישיו", "לשם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev rivalTests (otherCanEat priorFitness : Bool) := (otherCanEat, priorFitness)
abbrev relocated (bed utensils : Bool) := bed && utensils

def inPassage (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 38).take 1 = ["חנניה"]) else
  false

theorem textualCase  :
    (inPassage «hananyah» = true ∧
     (words.drop 9).take 11 = ["כשם", "שמערבין", "לגדול", "ביום", "הכפורים", "כן", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה"] ∧
     (words.drop 22).take 12 = ["התם", "איכא", "סעודה", "הראויה", "מבעוד", "יום", "הכא", "ליכא", "סעודה", "הראויה", "מבעוד", "יום"]) ∧
    (rivalTests true true = (true,true) ∧ rivalTests true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b u : Bool) :
    (inPassage «hananyah» = true ∧
     (words.drop 38).take 2 = ["חנניה", "אומר"] ∧
     (words.drop 49).take 7 = ["עד", "שיוציא", "מטתו", "וכל", "כלי", "תשמישיו", "לשם"]) ∧
    (relocated b u = false ↔ b = false ∨ u = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases u <;> decide

end Talmud.PriorFitnessOfTheEruvMeal
