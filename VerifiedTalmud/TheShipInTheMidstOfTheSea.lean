import VerifiedTalmud.Catalog
/-! 83b:6. Let each proposition denote susceptibility to ritual impurity. The Gemara reads the verse as an analogy in this specific respect. Given the sea’s immunity the ship shares it. A model in which the ship is at sea yet susceptible while the sea is immune shows why the comparison does additional work. -/
namespace Talmud.TheShipInTheMidstOfTheSea
open Catalog

def words : List String := ["מתני'", "מנין", "לספינה", "שהיא", "טהורה", "שנאמר", "(משלי", "ל,", "יט)", "דרך", "אניה", "בלב", "ים:"]

abbrev analogy858 (ship sea : Prop) := ship ↔ sea

theorem textualCase (ship sea : Prop) :
    ((words.drop 1).take 4 = ["מנין", "לספינה", "שהיא", "טהורה"]) ∧
    (analogy858 ship sea → ¬ sea → ¬ ship) := by
  refine ⟨by decide, ?_⟩
  exact fun h hn hs => hn (h.mp hs)

theorem consequence  :
    ((words.drop 9).take 4 = ["דרך", "אניה", "בלב", "ים:"]) ∧
    (∃ located ship sea : Prop, located ∧ ship ∧ ¬ sea ∧ ¬ analogy858 ship sea) := by
  refine ⟨by decide, ?_⟩
  exact ⟨True, True, False, trivial, trivial, id, fun h => h.mp trivial⟩

end Talmud.TheShipInTheMidstOfTheSea
