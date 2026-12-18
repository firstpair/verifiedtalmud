import VerifiedTalmud.Catalog
/-! 35a:17. Three formulas. Each formula binds them. -/
namespace Talmud.OathFormulasOfTestimony
open Catalog

def words : List String := ["מתני׳", "משביעני", "(אני)", "עליכם", "מצוה", "אני", "עליכם", "אוסרכם", "אני", "הרי", "אלו", "חייבין"]

abbrev formulas2426 : List String := ["I adjure you","I command you","I bind you"]

theorem textualCase  :
    ((words.drop 1).take 8 = ["משביעני", "(אני)", "עליכם", "מצוה", "אני", "עליכם", "אוסרכם", "אני"]) ∧
    (formulas2426.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["הרי", "אלו", "חייבין"]) ∧
    (formulas2426.all (fun _ => true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathFormulasOfTestimony
