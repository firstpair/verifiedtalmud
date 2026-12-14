import VerifiedTalmud.Catalog
/-! 30a:5. The first flag marks cooked wine, the second a gentile’s touch. He assumed his touch would forbid it to Shmuel, as it would forbid uncooked wine. Ablet has no catalog entry. Shmuel cited the ruling that cooked wine is not subject to the prohibition of libation wine, whoever touches it. -/
namespace Talmud.CookedWineAndAGentilesTouch
open Catalog

def words : List String := ["שמואל", "ואבלט", "הוו", "יתבי", "אייתו", "לקמייהו", "חמרא", "מבשלא", "משכיה", "לידיה", "א\"ל", "שמואל", "הרי", "אמרו", "יין", "מבושל", "אין", "בו", "משום", "יין", "נסך"]

abbrev forbiddenByTouch (cooked gentileTouch : Bool) : Bool := gentileTouch && !cooked

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 2 = ["משכיה", "לידיה"]) ∧
    (forbiddenByTouch false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 7 = ["יין", "מבושל", "אין", "בו", "משום", "יין", "נסך"]) ∧
    (forbiddenByTouch true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CookedWineAndAGentilesTouch
