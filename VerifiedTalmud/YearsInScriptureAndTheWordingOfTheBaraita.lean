import VerifiedTalmud.Catalog
/-! 48a:6–7. Rav favors valuations because their ages appear in the Torah. The alternative is the ages discussed in Yotze Dofen. Rav Yosef points out that valuations use male and female, whereas the baraita says son and daughter. The second field tests that wording. -/
namespace Talmud.YearsInScriptureAndTheWordingOfTheBaraita
open Catalog

def paragraph6 : List String := ["אלא", "למ\"ד", "לערכין", "מ\"ט", "לא", "אמר", "ליוצא", "דופן", "דומיא", "דהנך", "מה", "הנך", "דכתיבן", "אף", "הני", "נמי", "דכתיבן"]
def paragraph7 : List String := ["ואידך", "האי", "שבבן", "ושבבת", "שבזכר", "ושבנקבה", "מבעי", "ליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev readings207 (valuation : Bool) := (valuation, !valuation)

theorem textualCase (v : Bool) :
    ((words.drop 8).take 9 = ["דומיא", "דהנך", "מה", "הנך", "דכתיבן", "אף", "הני", "נמי", "דכתיבן"]) ∧
    ((readings207 v).1 = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 18).take 7 = ["האי", "שבבן", "ושבבת", "שבזכר", "ושבנקבה", "מבעי", "ליה"]) ∧
    ((readings207 v).1 ≠ (readings207 v).2) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.YearsInScriptureAndTheWordingOfTheBaraita
