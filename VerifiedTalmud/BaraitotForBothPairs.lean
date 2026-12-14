import VerifiedTalmud.Catalog
/-! 73b:14. One baraita accords with Rav and Shmuel and another with Rabbi Yoḥanan and Reish Lakish (written ר״ל, not named here): one each, two in all. The flags mark a supporting baraita for each side. Both are taught, so neither view is refuted. -/
namespace Talmud.BaraitotForBothPairs
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "ושמואל", "תניא", "כוותיה", "דרבי", "יוחנן", "ור\"ל"]

abbrev supportingBaraitot (forRavShmuel forYochanan : Nat) : Nat := forRavShmuel + forYochanan
abbrev bothSupported (first second : Bool) : Bool := first && second

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["דרב", "ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["תניא", "כוותיה", "דרב", "ושמואל"]) ∧
    (a = 1 → b = 1 → supportingBaraitot a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold supportingBaraitot
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["תניא", "כוותיה", "דרבי", "יוחנן"]) ∧
    (bothSupported a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BaraitotForBothPairs
