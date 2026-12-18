import VerifiedTalmud.Catalog
/-! 7b:12–13. The flags say whether a full measure was collected at the outset and whether the priest must wipe the bottom. Wiping is excluded by “dip”. -/
namespace Talmud.DipAndInTheBlood
open Catalog

def paragraph12 : List String := ["ואיצטריך", "למכתב", "וטבל", "ואיצטריך", "למכתב", "בדם", "דאי", "כתב", "רחמנא", "וטבל", "הוה", "אמינא", "אע\"ג", "דלא", "קיבל", "שיעור", "טבילות", "(דהיינו", "הזאה", "ז'", "פעמים)", "מעיקרו", "כתב", "רחמנא", "בדם"]
def paragraph13 : List String := ["ואי", "כתב", "רחמנא", "בדם", "הוה", "אמינא", "אפילו", "מספיג", "כתב", "רחמנא", "וטבל"]

def words : List String := paragraph12 ++ paragraph13
abbrev valid2258 (fullInitially wipes : Bool) := fullInitially && !wipes

theorem textualCase  :
    ((words.drop 10).take 7 = ["הוה", "אמינא", "אע\"ג", "דלא", "קיבל", "שיעור", "טבילות"]) ∧
    (valid2258 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 8 = ["ואי", "כתב", "רחמנא", "בדם", "הוה", "אמינא", "אפילו", "מספיג"]) ∧
    (valid2258 true true = false ∧ valid2258 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DipAndInTheBlood
