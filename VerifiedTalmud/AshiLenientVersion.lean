import VerifiedTalmud.Catalog
/-! 59b:6. A true flag marks the cast metal kind and a false flag the woven kind. This models the second opinion in the dispute. A true flag marks an important woman. -/
namespace Talmud.AshiLenientVersion
open Catalog

def words : List String := ["רב", "אשי", "מתני", "לקולא", "דארוקתא", "דכולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "דאניסכא", "מר", "סבר", "דילמא", "שלפא", "ומחויא", "ואתי", "לאתויי", "ומר", "סבר", "מאן", "דרכה", "למיפק", "בכלילא", "אשה", "חשובה", "ואשה", "חשובה", "לא", "שלפא", "ומחויא"]

abbrev disputed (cast : Bool) := cast
abbrev concern (important : Bool) := !important

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 9 = ["דארוקתא", "דכולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "דאניסכא"]) ∧
    (disputed c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 28).take 5 = ["ואשה", "חשובה", "לא", "שלפא", "ומחויא"]) ∧
    (concern i = false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AshiLenientVersion
