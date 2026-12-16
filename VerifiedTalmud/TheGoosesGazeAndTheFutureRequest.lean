import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:7. Represent the two features in Rava’s proverb by a lowered posture and a forward gaze. Neither alone gives the full comparison. Take the deferential address as given. The request to be remembered when things improve provides the second feature. -/
namespace Talmud.TheGoosesGazeAndTheFutureRequest
open Catalog

def words : List String := ["א\"ל", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "שפיל", "ואזיל", "בר", "אווזא", "ועיניה", "מטייפי", "אמר", "ליה", "דכתיב", "(שמואל", "א", "כה,", "לא)", "והטיב", "ה'", "לאדני", "וזכרת", "[את]", "אמתך"]

abbrev paired106 (low gazeAhead : Bool) := low && gazeAhead

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  false

theorem textualCase (l g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 1).take 4 = ["רבא", "לרבה", "בר", "מרי"] ∧
     (words.drop 10).take 6 = ["שפיל", "ואזיל", "בר", "אווזא", "ועיניה", "מטייפי"]) ∧
    (paired106 l g = true ↔ l = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases g <;> decide

theorem consequence (request : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 23).take 6 = ["והטיב", "ה'", "לאדני", "וזכרת", "[את]", "אמתך"]) ∧
    (paired106 true request = true ↔ request = true) := by
  refine ⟨by decide, ?_⟩
  cases request <;> decide

end Talmud.TheGoosesGazeAndTheFutureRequest
