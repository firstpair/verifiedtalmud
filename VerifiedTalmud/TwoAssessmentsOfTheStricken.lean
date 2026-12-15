import VerifiedTalmud.Catalog
/-! 78b:8–9. The flags mark an assessment of death, actual death, Rabbi Neḥemya’s view, and an improvement before death. For him the second covers one who improved and then died, who is exempt. The flags are as before. One assessed for death who lived, and one assessed for life who died, are both not executed. -/
namespace Talmud.TwoAssessmentsOfTheStricken
open Catalog

def paragraph8 : List String := ["בשלמא", "לרבי", "נחמיה", "היינו", "דכתיבי", "תרי", "אומדני", "חד", "אמדוהו", "למיתה", "וחיה", "וחד", "אמדוהו", "למיתה", "והקל", "ממה", "שהיה", "אלא", "לרבנן", "תרי", "אומדני", "למה", "לי"]
def paragraph9 : List String := ["חד", "אמדוהו", "למיתה", "וחיה", "וחד", "אמדוהו", "לחיים", "ומת"]

def words : List String := paragraph8 ++ paragraph9
abbrev assessments : Nat := 2
abbrev executed (predictedDeath died nehemya improvedFirst : Bool) : Bool := predictedDeath && died && !(nehemya && improvedFirst)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 1).take 2 = ["לרבי", "נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 7).take 10 = ["חד", "אמדוהו", "למיתה", "וחיה", "וחד", "אמדוהו", "למיתה", "והקל", "ממה", "שהיה"]) ∧
    (assessments = 2 ∧ executed true true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r i : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 23).take 8 = ["חד", "אמדוהו", "למיתה", "וחיה", "וחד", "אמדוהו", "לחיים", "ומת"]) ∧
    (executed true false r i = false ∧ executed false true r i = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.TwoAssessmentsOfTheStricken
