import VerifiedTalmud.Catalog
/-! 3a:10–11. The first flag says it is the Sabbatical Year, the second that the hoeing strengthens the trees. The verse is read as forbidding light hoeing and clearing stones. There are two kinds of light hoeing: to strengthen the trees is forbidden, to seal cracks is permitted. Rav Ukva bar Ḥama is taken to be Mar Ukva bar Ḥama (the catalog lists רב עוקבא בר חמא as his name). -/
namespace Talmud.LightHoeingToStrengthenOrToSeal
open Catalog

def paragraph10 : List String := ["וקשקוש", "בשביעית", "מי", "שרי", "והא", "כתיב", "(שמות", "כג,", "יא)", "והשביעית", "תשמטנה", "ונטשתה", "תשמטנה", "מלקשקש", "ונטשתה", "מלסקל"]
def paragraph11 : List String := ["אמר", "רב", "עוקבא", "בר", "חמא", "תרי", "קשקושי", "הוו", "חד", "אברויי", "אילני", "וחד", "סתומי", "פילי", "אברויי", "אילן", "אסור", "סתומי", "פילי", "שרי"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbidden (sabbatical strengthens : Bool) : Bool := sabbatical && strengthens

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((words.drop 17).take 4 = ["רב", "עוקבא", "בר", "חמא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     (words.drop 12).take 4 = ["תשמטנה", "מלקשקש", "ונטשתה", "מלסקל"]) ∧
    (forbidden true true = true ∧ forbidden false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y s : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     (words.drop 30).take 6 = ["אברויי", "אילן", "אסור", "סתומי", "פילי", "שרי"]) ∧
    (forbidden y false = false ∧ forbidden true s = s) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

end Talmud.LightHoeingToStrengthenOrToSeal
