import VerifiedTalmud.Catalog
/-! 83b:15–16. The travelers use the traces of the meal as a sign to the wife. The saying contrasts the pork episode before a meal with the fatal outcome linked to omitted final washing. -/
namespace Talmud.LentilsAndTheTwoWashings
open Catalog

def paragraph15 : List String := ["משכוהו", "ועיילוהו", "לחנותא", "חזו", "טלפחי", "אשפמיה", "אזלו", "ויהבו", "סימנא", "לדביתהו", "ושקלוהו", "לכיסייהו", "ואייתו", "אזל", "איהו", "וקטליה", "לאיתתיה"]
def paragraph16 : List String := ["היינו", "(דתנן)", "מים", "ראשונים", "האכילו", "בשר", "חזיר", "מים", "אחרונים", "הרגו", "את", "הנפש"]

def words : List String := paragraph15 ++ paragraph16
abbrev consequences368 (finalWash : Bool) := if finalWash then ["lentils","sign","purses","death"] else ["pork"]

theorem textualCase  :
    ((words.drop 3).take 3 = ["חזו", "טלפחי", "אשפמיה"] ∧
     (words.drop 7).take 5 = ["ויהבו", "סימנא", "לדביתהו", "ושקלוהו", "לכיסייהו"]) ∧
    ((consequences368 true).take 3 = ["lentils","sign","purses"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 10 = ["מים", "ראשונים", "האכילו", "בשר", "חזיר", "מים", "אחרונים", "הרגו", "את", "הנפש"]) ∧
    ((consequences368 false).getLast? = some "pork" ∧ (consequences368 true).getLast? = some "death") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LentilsAndTheTwoWashings
