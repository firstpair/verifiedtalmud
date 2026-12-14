import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 108b:12. Rabba Zuti asks about an animal stolen by force, returned by the thief to the bailee’s house, and then lost through negligence. The question is left unresolved, so the model states each side conditionally. -/
namespace Talmud.StolenReturnedAndDied
open Catalog

def words : List String := ["רבה", "זוטי", "בעי", "לה", "הכי", "נגנבה", "באונס", "והחזיר", "גנב", "בבית", "שומר", "ומתה", "בפשיעה", "מהו", "מי", "אמרינן", "כיון", "דנגנבה", "באונס", "כליא", "ליה", "שמירתו", "או", "דלמא", "כיון", "דהדרה", "הדרה", "לשמירתו", "תיקו:"]

abbrev liable (returnRestoresCharge diedByNegligence : Bool) := returnRestoresCharge && diedByNegligence

def inPassage (p : Person) : Bool :=
  if p = «rabbah-zuti» then decide ((words.drop 0).take 3 = ["רבה", "זוטי", "בעי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-zuti» = true ∧
     (words.drop 16).take 6 = ["כיון", "דנגנבה", "באונס", "כליא", "ליה", "שמירתו"]) ∧
    (liable false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-zuti» = true ∧
     (words.drop 24).take 5 = ["כיון", "דהדרה", "הדרה", "לשמירתו", "תיקו:"]) ∧
    (liable true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.StolenReturnedAndDied
