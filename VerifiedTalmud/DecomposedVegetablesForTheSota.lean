import VerifiedTalmud.Catalog
/-! 16b:3–4. The first flag marks matter that becomes dust, the second ash. Decomposed vegetable matter may be brought. Rav Huna bar Ashi is not in the catalog. No: decomposed vegetables become dust; ash does not. -/
namespace Talmud.DecomposedVegetablesForTheSota
open Catalog

def paragraph3 : List String := ["מאי", "הוי", "עלה", "ת\"ש", "דאמר", "רב", "הונא", "בר", "אשי", "אמר", "רב", "אין", "שם", "עפר", "מביא", "רקבובית", "ירק", "ומקדש"]
def paragraph4 : List String := ["ולא", "היא", "רקבובית", "ירק", "הוא", "דהואי", "עפר", "אפר", "לא", "הואי", "עפר"]

def words : List String := paragraph3 ++ paragraph4
abbrev usable (becomesDust isAsh : Bool) : Bool := becomesDust && !isAsh

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 7 = ["אין", "שם", "עפר", "מביא", "רקבובית", "ירק", "ומקדש"]) ∧
    (usable d a = true ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 20).take 9 = ["רקבובית", "ירק", "הוא", "דהואי", "עפר", "אפר", "לא", "הואי", "עפר"]) ∧
    (usable true false = true ∧ usable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DecomposedVegetablesForTheSota
