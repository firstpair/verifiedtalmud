import VerifiedTalmud.Catalog
/-! 72b:14. The first flag marks the conditional betrothal followed by plain marriage, the second Rav’s view. Shmuel does not require a bill. Abaye’s comment follows and is not modeled. Rav requires a bill of divorce; Shmuel does not. -/
namespace Talmud.ConditionalBetrothalPlainMarriage
open Catalog

def words : List String := ["איתמר", "קידשה", "על", "תנאי", "וכנסה", "סתם", "רב", "אמר", "צריכה", "הימנו", "גט", "ושמואל", "אמר", "אינה", "צריכה", "הימנו", "גט", "אמר", "אביי"]

abbrev needsGet (conditionalBetrothal ravView : Bool) := conditionalBetrothal && ravView
def holderOf (requiresGet : Bool) : Person := if requiresGet then «rav» else «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["רב", "אמר", "צריכה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 3 = ["ושמואל", "אמר", "אינה"]) else
  if p = «abaye» then decide ((words.drop 17).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 10 = ["קידשה", "על", "תנאי", "וכנסה", "סתם", "רב", "אמר", "צריכה", "הימנו", "גט"]) ∧
    (needsGet true true = true ∧ needsGet true false = false ∧ needsGet false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["ושמואל", "אמר", "אינה", "צריכה", "הימנו", "גט"]) ∧
    (holderOf true = «rav» ∧ holderOf false = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConditionalBetrothalPlainMarriage
