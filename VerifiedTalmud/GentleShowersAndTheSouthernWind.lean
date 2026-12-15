import VerifiedTalmud.Catalog
/-! 25b:4. Hold the southern wind fixed. The answer distinguishes a gentle shower from a downpour in reconciling the two descriptions. The reconciliation separates the conditions rather than assigning incompatible results to one case. -/
namespace Talmud.GentleShowersAndTheSouthernWind
open Catalog

def words : List String := ["והאמר", "מר", "רוח", "דרומית", "מעלה", "רביבים", "ומגדלת", "עשבים", "לא", "קשיא", "הא", "דאתיא", "מטרא", "בניחותא", "הא", "בשפיכותא"]

abbrev outcome73 (gentle : Bool) := if gentle then "growth" else "damage"

theorem textualCase (g : Bool) :
    ((words.drop 2).take 6 = ["רוח", "דרומית", "מעלה", "רביבים", "ומגדלת", "עשבים"] ∧
     (words.drop 10).take 4 = ["הא", "דאתיא", "מטרא", "בניחותא"]) ∧
    (outcome73 g = "growth" ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 8).take 8 = ["לא", "קשיא", "הא", "דאתיא", "מטרא", "בניחותא", "הא", "בשפיכותא"]) ∧
    (outcome73 g ≠ outcome73 (!g) ∧ ¬ (outcome73 g = "growth" ∧ outcome73 g = "damage")) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GentleShowersAndTheSouthernWind
