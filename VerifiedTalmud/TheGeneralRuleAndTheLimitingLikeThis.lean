import VerifiedTalmud.Catalog
/-! 84a:17. Model disregard of the condition. Impossible means physically impossible, forbidden means legally prohibited. Fix the example of eating pork and vary only the interpreter. -/
namespace Talmud.TheGeneralRuleAndTheLimitingLikeThis
open Catalog

def words : List String := ["לאביי", "כלל", "לאתויי", "בשר", "חזיר", "לרבא", "כזה", "למעוטי", "בשר", "חזיר"]

abbrev voices := («abaye»,«rava»)
abbrev waived (abaye impossible forbidden : Bool) := impossible || (abaye && forbidden)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  false

theorem textualCase (i f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["לאביי", "כלל", "לאתויי", "בשר", "חזיר", "לרבא", "כזה", "למעוטי", "בשר", "חזיר"]) ∧
    (voices = («abaye»,«rava») ∧ (waived true i f ≠ waived false i f ↔ i = false ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["כלל", "לאתויי", "בשר", "חזיר"] ∧
     (words.drop 6).take 4 = ["כזה", "למעוטי", "בשר", "חזיר"]) ∧
    (waived a false true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheGeneralRuleAndTheLimitingLikeThis
