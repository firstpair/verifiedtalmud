import VerifiedTalmud.Catalog
/-! 54b:2–3. ATTRIBUTION Identify the starting images of the three expositions, without asserting that the cosmologies exclude one another. -/
namespace Talmud.CreationReadings
open Catalog

inductive Image where | center | edges | stone deriving DecidableEq
def reports : List (Person × Image) := [(«rabbi-eliezer-b-hyrcanus»,.center),(«rabbi-yehoshua-b-hananyah»,.edges),(«rabbi-yitzhak-nappaha»,.stone)]

theorem recover (p : Person) : (p,Image.stone) ∈ reports ↔ p = «rabbi-yitzhak-nappaha» := by simp [reports]

theorem distinguish (i : Image) :
    ((«rabbi-eliezer-b-hyrcanus»,i) ∈ reports ∨ («rabbi-yehoshua-b-hananyah»,i) ∈ reports) ↔ i ≠ .stone := by cases i <;> decide

end Talmud.CreationReadings
