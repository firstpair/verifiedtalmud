import VerifiedTalmud.Catalog
/-! 13a:8–9. The first flag marks a species whose name was differentiated before the Torah was given, the second that the Torah was particular about it. Bitter herbs were not differentiated, so every kind is fit. Abaye explains by the time the name was given; Rava says the name is plain and the marsh only says where they grow. -/
namespace Talmud.BitterHerbsOfTheMarsh
open Catalog

def paragraph8 : List String := ["אמר", "אביי", "כל", "שנשתנה", "שמו", "קודם", "מתן", "תורה", "ובאת'", "תורה", "והקפידה", "עליה", "בידוע", "שיש", "לו", "שם", "לווי", "והני", "לא", "נשתנה", "שמייהו", "קודם", "מתן", "תורה", "כלל"]
def paragraph9 : List String := ["רבא", "אמר", "הני", "מרריתא", "סתמא", "שמייהו", "והאי", "דקרי", "להו", "מרריתא", "דאגמא", "משום", "דמשתכח", "באגמא"]

def words : List String := paragraph8 ++ paragraph9
abbrev hasModifierName (namedBeforeTorah torahParticular : Bool) := namedBeforeTorah && torahParticular
def explainer (nameIsPlain : Bool) : Person := if nameIsPlain then «rava» else «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "כל"]) else
  if p = «rava» then decide ((words.drop 25).take 3 = ["רבא", "אמר", "הני"]) else
  false

theorem textualCase (t n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 15 = ["כל", "שנשתנה", "שמו", "קודם", "מתן", "תורה", "ובאת'", "תורה", "והקפידה", "עליה", "בידוע", "שיש", "לו", "שם", "לווי"]) ∧
    (hasModifierName true true = true ∧ hasModifierName false t = false ∧ hasModifierName n false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 6 = ["רבא", "אמר", "הני", "מרריתא", "סתמא", "שמייהו"]) ∧
    (explainer false = «abaye» ∧ explainer true = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BitterHerbsOfTheMarsh
