import VerifiedTalmud.Catalog
/-! 108a:5. Encode the stated sensitivity as a one-way constraint on enjoyment. The special explanation leaves both possibilities open for someone without this sensitivity. -/
namespace Talmud.SheshetsSensitivityAndTheEveningMeal
open Catalog

def words : List String := ["אמרי", "לא", "שאני", "רב", "ששת", "דאיסתניס", "הוה", "דאי", "טעים", "בצפרא", "מידי", "לאורת'", "לא", "הוה", "מהני", "ליה", "מיכלא:"]

abbrev compatibleMeal (sensitive tasted enjoys : Bool) := !(sensitive && tasted && enjoys)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 4 = ["דאי", "טעים", "בצפרא", "מידי"]) ∧
    (compatibleMeal true true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 5 = ["שאני", "רב", "ששת", "דאיסתניס", "הוה"]) ∧
    (compatibleMeal false t true = true ∧ compatibleMeal false t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SheshetsSensitivityAndTheEveningMeal
