import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 39a:6. TRANSMISSION Rav Yosef corrects an attribution. A separate report from Usha corroborates the count, without deciding between two proposed authors of the first report. -/
namespace Talmud.WindingQuota
open Catalog

abbrev reports (p source : Person) :=
  (p = «rabbah-b-nachmani» ∧ source = «rav») ∨ (p = «rav-yosef-b-chiyya» ∧ source = «shmuel-(amora)») ∨ (p = «rabbah-bar-bar-chanah» ∧ source = «rabbi-yoshiah-from-usha»)

def meetsQuota (p : Person) (plain quota : Nat) :=
  (∃ r, reports r p) ∧ quota ≤ plain + 1

def attribution6 : List String := ["יתיב", "רבה", "וקאמר", "משמיה", "דרב", "חוט", "של", "כרך", "עולה", "מן", "המנין", "אמר", "ליה", "רב", "יוסף", "שמואל", "אמרה", "ולא", "רב", "איתמר", "נמי", "אמר", "רבה", "בר", "בר", "חנה", "סח", "לי", "רבי", "יאשיה", "דמן", "אושא", "חוט", "של", "כרך", "עולה", "לה", "מן", "המנין"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution6.drop 22).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution6.drop 13).take 2 = ["רב", "יוסף"]) else
  false

theorem agreement (n k : Nat) : (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    (meetsQuota «rabbi-yoshiah-from-usha» n k ↔ meetsQuota «shmuel-(amora)» n k) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h => ⟨⟨«rav-yosef-b-chiyya»,by decide⟩,h.2⟩, fun h => ⟨⟨«rabbah-bar-bar-chanah»,by decide⟩,h.2⟩⟩

theorem decisive (n k : Nat) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    ((meetsQuota «rabbi-yoshiah-from-usha» n k ∧ n < k) ↔ n + 1 = k) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have := h.1.2
    omega
  · intro h
    exact ⟨⟨⟨«rabbah-bar-bar-chanah»,by decide⟩,by omega⟩,by omega⟩

theorem correction : reports «rabbah-b-nachmani» «rav» ∧ reports «rav-yosef-b-chiyya» «shmuel-(amora)» ∧ ¬reports «rav-yosef-b-chiyya» «rav» := by decide

end Talmud.WindingQuota
