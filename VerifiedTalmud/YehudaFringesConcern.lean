import VerifiedTalmud.Catalog
/-! 43a:10–11. The flags record a traveler joining the wearer on the road and then killing him. The concern joins both events. Count one blessing for each morning, as the report says. -/
namespace Talmud.YehudaFringesConcern
open Catalog

def paragraph10 : List String := ["מאי", "טעמא", "הכא", "תרגימו", "משום", "זונה", "רב", "יהודה", "אמר", "שמא", "יתלוה", "עמו", "בדרך", "ויהרגנו"]
def paragraph11 : List String := ["רב", "יהודה", "רמי", "תכילתא", "לפרזומא", "דאינשי", "ביתיה", "ומברך", "כל", "צפרא", "להתעטף", "בציצית"]

def words : List String := paragraph10 ++ paragraph11
abbrev danger (joins kills : Bool) := joins && kills

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (j k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 5 = ["שמא", "יתלוה", "עמו", "בדרך", "ויהרגנו"]) ∧
    (danger j k = true ↔ j = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases k <;> decide

theorem consequence (b d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 5 = ["ומברך", "כל", "צפרא", "להתעטף", "בציצית"]) ∧
    (b = d → 0 < d → 0 < b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YehudaFringesConcern
