import VerifiedTalmud.Catalog
/-! 47b:1. The one who says she does not acquire it follows Rabbi Elazar ben Azarya: the husband wrote the addition only on condition of marrying her. The first flag marks following him, the second that he married her. The one who says she acquires it follows the Rabbis, so even without marriage she keeps the addition. -/
namespace Talmud.AdditionOnConditionOfMarriage
open Catalog

def words : List String := ["שלא", "כתב", "לה", "אלא", "על", "מנת", "לכונסה", "למאן", "דאמר", "לא", "זכה", "כרבי", "אלעזר", "בן", "עזריה", "ומאן", "דאמר", "זכה", "כרבנן"]

abbrev acquiresAddition (followsElazarBenAzarya married : Bool) : Bool := married || !followsElazarBenAzarya
abbrev firstView : Person := «rabbi-elazar-b-azaryah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 11).take 4 = ["כרבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 7).take 8 = ["למאן", "דאמר", "לא", "זכה", "כרבי", "אלעזר", "בן", "עזריה"]) ∧
    (firstView = «rabbi-elazar-b-azaryah» ∧ acquiresAddition true false = false ∧ acquiresAddition true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 15).take 4 = ["ומאן", "דאמר", "זכה", "כרבנן"]) ∧
    (acquiresAddition false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdditionOnConditionOfMarriage
