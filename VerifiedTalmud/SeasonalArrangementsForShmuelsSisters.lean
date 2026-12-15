import VerifiedTalmud.Catalog
/-! 67a:1–2. Model the suggested loss of adhering mud on the return walk. If it falls away, the later observation cannot distinguish the two initial states. The agent is Shmuel’s father, preparing baths and mats for his daughters in the two respective seasons. -/
namespace Talmud.SeasonalArrangementsForShmuelsSisters
open Catalog

def paragraph1 : List String := ["בנמל", "אע\"ג", "דהשתא", "ליכא", "אימר", "ברדיוני", "נפל"]
def paragraph2 : List String := ["אבוה", "דשמואל", "עבד", "לבנתיה", "מקוואות", "ביומי", "ניסן", "ומפצי", "ביומי", "תשרי"]

def words : List String := paragraph1 ++ paragraph2
abbrev father := «avuha-di-shmuel»
abbrev visible (present fell : Bool) := present && !fell
abbrev preparations := (paragraph2.drop 4).take 6

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 7).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 0).take 7 = ["בנמל", "אע\"ג", "דהשתא", "ליכא", "אימר", "ברדיוני", "נפל"]) ∧
    (visible true f = visible false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 7).take 4 = ["אבוה", "דשמואל", "עבד", "לבנתיה"] ∧
     (words.drop 11).take 6 = ["מקוואות", "ביומי", "ניסן", "ומפצי", "ביומי", "תשרי"]) ∧
    (father = «avuha-di-shmuel» ∧ preparations = ["מקוואות","ביומי","ניסן","ומפצי","ביומי","תשרי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeasonalArrangementsForShmuelsSisters
