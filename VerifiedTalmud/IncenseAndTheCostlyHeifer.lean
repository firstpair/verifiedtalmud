import VerifiedTalmud.Catalog
/-! 12a:1–2. Incense cannot be left to graze until it develops a blemish. The first flag is that the item is an animal; the second that it is costly. Perhaps the heifer is different because it is costly. The first flag is that the item is an animal; the second that it is costly. -/
namespace Talmud.IncenseAndTheCostlyHeifer
open Catalog

def paragraph1 : List String := ["שאני", "קטורת", "דלא", "בר", "רעיה", "היא"]
def paragraph2 : List String := ["אלא", "רבנן", "דפרה", "דלמא", "שאני", "פרה", "דדמיה", "יקרין"]

def words : List String := paragraph1 ++ paragraph2
abbrev leftToGraze (animal : Bool) (costly : Bool) : Bool := animal && !costly

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["שאני", "קטורת", "דלא", "בר", "רעיה", "היא"]) ∧
    (leftToGraze false c = false ∧ leftToGraze true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    ((words.drop 9).take 5 = ["דלמא", "שאני", "פרה", "דדמיה", "יקרין"]) ∧
    (leftToGraze true true = false ∧ leftToGraze a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.IncenseAndTheCostlyHeifer
