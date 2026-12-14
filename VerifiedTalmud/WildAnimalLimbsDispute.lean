import VerifiedTalmud.Catalog
/-! 34a:13–14. A true flag marks a wild animal, as against a non-kosher domesticated one. A true flag selects Rabbi Yoḥanan’s view, which finds a positive commandment violated. Reish Lakish finds none. -/
namespace Talmud.WildAnimalLimbsDispute
open Catalog

def paragraph13 : List String := ["א\"ל", "רבי", "יעקב", "לרבי", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "באברי", "בהמה", "טמאה", "דכולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בחיה", "והכי", "איתמר", "רבי", "יוחנן", "אמר", "עובר", "בעשה", "ריש", "לקיש", "אמר", "אינו", "עובר", "בולא", "כלום"]
def paragraph14 : List String := ["רבי", "יוחנן", "אמר", "עובר", "בעשה", "בהמה", "אין", "חיה", "לא", "ריש", "לקיש", "אמר", "אינו", "עובר", "עליו", "בולא", "כלום", "ההוא", "למצוה"]

def words : List String := paragraph13 ++ paragraph14
abbrev disputed (wild : Bool) := wild
abbrev violates (yohanan : Bool) := yohanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 1 = ["לקיש"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 10 = ["באברי", "בהמה", "טמאה", "דכולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בחיה"]) ∧
    (disputed w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 9 = ["רבי", "יוחנן", "אמר", "עובר", "בעשה", "בהמה", "אין", "חיה", "לא"] ∧
     (words.drop 45).take 5 = ["אינו", "עובר", "עליו", "בולא", "כלום"]) ∧
    (violates a ≠ violates b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WildAnimalLimbsDispute
