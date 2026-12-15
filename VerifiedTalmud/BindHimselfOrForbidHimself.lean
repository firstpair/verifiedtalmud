import VerifiedTalmud.Catalog
/-! 12a:7. Reading “he shall bind himself at his prayer”, a fast not accepted at the afternoon prayer would not take hold. The first flag marks acceptance at prayer, the second that reading. Emending one letter, the text says “he shall render himself prohibited”, which does not tie the fast to acceptance at prayer; under that reading the fast holds either way. -/
namespace Talmud.BindHimselfOrForbidHimself
open Catalog

def words : List String := ["מאי", "לאו", "ייסר", "עצמו", "בצלו", "לא", "יאסר", "עצמו"]

abbrev fastTakesHold (acceptedAtPrayer readBinds : Bool) : Bool := acceptedAtPrayer || !readBinds

theorem textualCase (r : Bool) :
    ((words.drop 2).take 3 = ["ייסר", "עצמו", "בצלו"]) ∧
    (fastTakesHold false true = false ∧ fastTakesHold true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    ((words.drop 5).take 3 = ["לא", "יאסר", "עצמו"]) ∧
    (fastTakesHold a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BindHimselfOrForbidHimself
