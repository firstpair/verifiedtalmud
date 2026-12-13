import VerifiedTalmud.Catalog
/-! 39a:6. TRANSMISSION Rav Yosef corrects an attribution. A separate report from Usha corroborates the count, without deciding between two proposed authors of the first report. -/
namespace Talmud.WindingQuota
open Catalog

abbrev reports (p source : Person) :=
  (p = «rabbah-b-nachmani» ∧ source = «rav») ∨ (p = «rav-yosef-b-chiyya» ∧ source = «shmuel-(amora)») ∨ (p = «rabbah-bar-bar-chanah» ∧ source = «rabbi-yoshiah-from-usha»)

def meetsQuota (p : Person) (plain quota : Nat) :=
  (∃ r, reports r p) ∧ quota ≤ plain + 1

theorem agreement (n k : Nat) : meetsQuota «rabbi-yoshiah-from-usha» n k ↔ meetsQuota «shmuel-(amora)» n k := by
  exact ⟨fun h => ⟨⟨«rav-yosef-b-chiyya»,by decide⟩,h.2⟩, fun h => ⟨⟨«rabbah-bar-bar-chanah»,by decide⟩,h.2⟩⟩

theorem decisive (n k : Nat) :
    (meetsQuota «rabbi-yoshiah-from-usha» n k ∧ n < k) ↔ n + 1 = k := by
  constructor
  · intro h
    have := h.1.2
    omega
  · intro h
    exact ⟨⟨⟨«rabbah-bar-bar-chanah»,by decide⟩,by omega⟩,by omega⟩

theorem correction : reports «rabbah-b-nachmani» «rav» ∧ reports «rav-yosef-b-chiyya» «shmuel-(amora)» ∧ ¬reports «rav-yosef-b-chiyya» «rav» := by decide

end Talmud.WindingQuota
