import VerifiedTalmud.Catalog
/-! 151a:1. The flag says whether he may discuss it. The negative. -/
namespace Talmud.NegativeFormulationExpected
open Catalog

def words : List String := ["האי", "כל", "שאני", "זכאי", "באמירתו", "רשאי", "אני", "בחשיכתו", "כל", "שאיני", "זכאי", "באמירתו", "איני", "רשאי", "בחשיכתו", "מיבעי", "ליה", "אלא", "אסיפא", "קאי", "אבל", "מחשיך", "הוא", "לשמור", "ומביא", "פירות", "בידו", "האי", "כל", "שאני", "זכאי", "בחשיכתו", "רשאי", "אני", "באמירתו", "מיבעי", "ליה"]

abbrev wait3301 (mayDiscuss : Bool) : Bool := mayDiscuss

theorem textualCase  :
    ((words.drop 0).take 8 = ["האי", "כל", "שאני", "זכאי", "באמירתו", "רשאי", "אני", "בחשיכתו"]) ∧
    (wait3301 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["כל", "שאיני", "זכאי", "באמירתו", "איני", "רשאי", "בחשיכתו", "מיבעי", "ליה"]) ∧
    (wait3301 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NegativeFormulationExpected
