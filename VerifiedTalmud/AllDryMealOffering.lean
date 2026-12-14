import VerifiedTalmud.Catalog
/-! 8b:7. The first flag is the supposed requirement and the second the presence of oil in the meal offering. This is the difficulty that leads the passage to reject the supposition about Shmuel’s view. -/
namespace Talmud.AllDryMealOffering
open Catalog

def words : List String := ["ואי", "ס\"ד", "קסבר", "שמואל", "אין", "מנחה", "קדושה", "עד", "שיהו", "כולן", "יבש", "שבה", "היכי", "משכחת", "לה", "והלא", "כולן", "לחים", "הן", "מפני", "השמן", "אלא", "ש\"מ", "קסבר", "שמואל", "האי", "בלא", "האי)"]

abbrev satisfiable (allDry hasOil : Bool) := !(allDry && hasOil)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 6 = ["והלא", "כולן", "לחים", "הן", "מפני", "השמן"]) ∧
    (satisfiable r true = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 3 = ["היכי", "משכחת", "לה"]) ∧
    (satisfiable r o = false ↔ r = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.AllDryMealOffering
