import VerifiedTalmud.Catalog
/-! 60a:15. The aligned text continues Rava’s exposition. Use the field itself to include damage to plowed ground and stones even without total destruction. Model the narrow reading entertained in the question. The additional terms defeat a restriction to field damage alone. -/
namespace Talmud.WhatTheWordFieldAdds
open Catalog

def words : List String := ["שדה", "למה", "לי", "לאתויי", "לחכה", "נירו", "וסכסכה", "אבניו", "ולכתוב", "רחמנא", "שדה", "ולא", "בעי", "הנך", "צריכא", "דאי", "כתב", "רחמנא", "שדה", "הוה", "אמינא", "מה", "שבשדה", "אין", "מידי", "אחרינא", "לא", "קמ\"ל"]

abbrev covers1339 (fieldTerm otherTerms fieldDamage : Bool) := if fieldDamage then fieldTerm else otherTerms

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["שדה", "למה", "לי"]) else
  false

theorem textualCase (other : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["שדה", "למה", "לי", "לאתויי", "לחכה", "נירו", "וסכסכה", "אבניו"]) ∧
    (covers1339 true other true = true ∧ covers1339 false other true = false) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 13 = ["דאי", "כתב", "רחמנא", "שדה", "הוה", "אמינא", "מה", "שבשדה", "אין", "מידי", "אחרינא", "לא", "קמ\"ל"]) ∧
    (covers1339 true false f ≠ covers1339 true true f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhatTheWordFieldAdds
