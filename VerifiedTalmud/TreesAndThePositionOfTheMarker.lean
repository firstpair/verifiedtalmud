import VerifiedTalmud.Catalog
/-! 6a:1–2. The question puts the grave inside and restricts the trees to the perimeter. Trees interspersed through the field remove the second premise of that picture. Given a marker near the trees, the proposed separation would require a marker far from the grave. Excluding that distance blocks the objection even if the trees are peripheral. -/
namespace Talmud.TreesAndThePositionOfTheMarker
open Catalog

def paragraph1 : List String := ["ודלמא", "טומאה", "מגואי", "ואילנות", "מבראי"]
def paragraph2 : List String := ["במסובכין", "ואיבעית", "אימא", "הא", "אמרן", "אין", "מרחיקין", "ציון", "ממקום", "טומאה", "שלא", "להפסיד", "את", "א\"י"]

def words : List String := paragraph1 ++ paragraph2
abbrev separated180 (outerOnly distant : Bool) := outerOnly && distant

theorem textualCase (d : Bool) :
    ((words.drop 0).take 5 = ["ודלמא", "טומאה", "מגואי", "ואילנות", "מבראי"] ∧
     (words.drop 5).take 1 = ["במסובכין"]) ∧
    (separated180 false d = false ∧ separated180 true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    ((words.drop 10).take 9 = ["אין", "מרחיקין", "ציון", "ממקום", "טומאה", "שלא", "להפסיד", "את", "א\"י"]) ∧
    (separated180 t false = false ∧ separated180 t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TreesAndThePositionOfTheMarker
