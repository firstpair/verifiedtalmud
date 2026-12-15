import VerifiedTalmud.Catalog
/-! 69b:14–15. Use applicability of the tereifa category to the species, independently of any particular injury. Transfer only the species filter. The two passages concern different impurity consequences. -/
namespace Talmud.TereifaAsASpeciesRestriction
open Catalog

def paragraph14 : List String := ["אלא", "טריפה", "מיבעי", "ליה", "למעוטי", "טמאה", "מי", "שיש", "במינה", "טריפה", "יצתה", "זו", "שאין", "במינה", "טריפה"]
def paragraph15 : List String := ["הכא", "נמי", "למעוטי", "עוף", "טמא", "שאין", "במינו", "טריפה"]

def words : List String := paragraph14 ++ paragraph15
abbrev withinScope (speciesSubject _bird : Bool) := speciesSubject

theorem textualCase (s : Bool) :
    ((words.drop 6).take 9 = ["מי", "שיש", "במינה", "טריפה", "יצתה", "זו", "שאין", "במינה", "טריפה"]) ∧
    (withinScope s false = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 15).take 8 = ["הכא", "נמי", "למעוטי", "עוף", "טמא", "שאין", "במינו", "טריפה"]) ∧
    (withinScope s true = withinScope s false ∧ withinScope false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TereifaAsASpeciesRestriction
