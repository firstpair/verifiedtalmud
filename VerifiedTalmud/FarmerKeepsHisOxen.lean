import VerifiedTalmud.Catalog
/-! 18a:8. The first flag selects Rabbi Eliezer’s view, the second says the animal is used for his livelihood. On that view the farmer keeps his yoke of oxen and the donkey driver his donkey. The first flag selects Rabbi Eliezer’s view, the second says the leper owns a ship. Following Rabbi Eliezer, property used for a livelihood is not counted, so the ship does not make him wealthy. -/
namespace Talmud.FarmerKeepsHisOxen
open Catalog

def words : List String := ["ותיפוק", "ליה", "משום", "ספינה", "הא", "מני", "ר\"א", "היא", "דתנן", "רבי", "אליעזר", "אומר", "אם", "היה", "איכר", "נותן", "לו", "צמדו", "וחמר", "נותן", "לו", "חמורו:"]

abbrev keepsWorkAnimal (eliezerView forLivelihood : Bool) := eliezerView && forLivelihood
abbrev countedAsWealth (eliezerView ownsShip : Bool) := ownsShip && !eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 6 = ["רבי", "אליעזר", "אומר", "אם", "היה", "איכר"]) else
  false

theorem textualCase (e l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 6 = ["אם", "היה", "איכר", "נותן", "לו", "צמדו"]) ∧
    (keepsWorkAnimal e l = true ↔ e = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["ותיפוק", "ליה", "משום", "ספינה"]) ∧
    (countedAsWealth e s = true ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.FarmerKeepsHisOxen
