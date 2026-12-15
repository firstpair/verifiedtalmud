import VerifiedTalmud.Catalog
/-! 60a:2–3. The first flag says the opening adds traffic, the second that the courtyard is his own; he may not burden partners with more traffic. The flag says the room is his house divided in two, or the upper room a loft; then no traffic is added. -/
namespace Talmud.ARoomDividedAndALoft
open Catalog

def paragraph2 : List String := ["לקח", "בית", "בחצר", "אחרת", "לא", "יפתחנו", "לחצר", "השותפין:", "מאי", "טעמא", "מפני", "שמרבה", "עליהם", "את", "הדרך"]
def paragraph3 : List String := ["אימא", "סיפא", "אלא", "אם", "רצה", "בונה", "את", "החדר", "לפנים", "מביתו", "ובונה", "עלייה", "על", "גבי", "ביתו", "והלא", "מרבה", "עליו", "את", "הדרך", "אמר", "רב", "הונא", "מאי", "חדר", "שחלקו", "בשנים", "ומאי", "עלייה", "אפתאי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayOpen (increasesTraffic : Bool) (ownCourtyard : Bool) : Bool := ownCourtyard || !increasesTraffic
abbrev buildingAllowed (p : Person) (dividedOrLoft : Bool) : Bool := decide (p = «rav-huna») && dividedOrLoft

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 36).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 10).take 5 = ["מפני", "שמרבה", "עליהם", "את", "הדרך"]) ∧
    (mayOpen a b = true ↔ (b = true ∨ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 38).take 7 = ["מאי", "חדר", "שחלקו", "בשנים", "ומאי", "עלייה", "אפתאי:"]) ∧
    (buildingAllowed «rav-huna» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ARoomDividedAndALoft
