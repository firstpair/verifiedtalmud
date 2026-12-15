import VerifiedTalmud.Catalog
/-! 34a:10–11. The new oven is excluded because of possible collapse. Assume the other oven is serviceable. Compare a tube with bellows, taking false to denote the permitted tube. -/
namespace Talmud.FestivalOvensAndAirflow
open Catalog

def paragraph10 : List String := ["ואין", "גוזזין", "את", "הירק", "בתספורת", "שלו", "אבל", "מתקנין", "את", "הקונדס", "ואת", "העכביות", "ומסיקין", "ואופין", "בפורני", "ומחמין", "חמין", "באנטיכי", "ואין", "אופין", "בפורני", "חדשה", "שמא", "תפחת:"]
def paragraph11 : List String := ["ת\"ר", "אין", "נופחין", "במפוח", "אבל", "נופחין", "בשפופרת", "ואין", "מתקנין", "את", "השפוד", "ואין", "מחדדין", "אותו", "ת\"ר", "אין", "מפצעין", "את", "הקנה", "לצלות", "בו", "מליח", "אבל", "מפצעין", "את", "האגוז", "במטלית", "ואין", "חוששין", "שמא", "תקרע:"]

def words : List String := paragraph10 ++ paragraph11
abbrev bakeAndBlow (newOven bellows : Bool) := !newOven && !bellows

theorem textualCase (n : Bool) :
    ((words.drop 12).take 3 = ["ומסיקין", "ואופין", "בפורני"] ∧
     (words.drop 18).take 6 = ["ואין", "אופין", "בפורני", "חדשה", "שמא", "תפחת:"]) ∧
    (bakeAndBlow n false = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n b : Bool) :
    ((words.drop 25).take 6 = ["אין", "נופחין", "במפוח", "אבל", "נופחין", "בשפופרת"]) ∧
    (bakeAndBlow n b = true ↔ n = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.FestivalOvensAndAirflow
