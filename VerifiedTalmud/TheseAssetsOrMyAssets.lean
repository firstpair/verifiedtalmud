import VerifiedTalmud.Catalog
/-! 42b:2–3. All agree in this case. The second flag marks the view of Rabbi Yoḥanan and Reish Lakish. Rav and Shmuel make no distinction between the two formulas. -/
namespace Talmud.TheseAssetsOrMyAssets
open Catalog

def paragraph2 : List String := ["מכל", "מקום", "קשיא", "אלא", "בנכסים", "אלו", "כ\"ע", "לא", "פליגי", "כי", "פליגי", "בנכסי"]
def paragraph3 : List String := ["רב", "ושמואל", "סברי", "ל\"ש", "נכסים", "אלו", "ל\"ש", "נכסי", "אדם", "אוסר", "ור'", "יוחנן", "ור\"ל", "סברי", "נכסים", "אדם", "אוסר", "נכסי", "אין", "אדם", "אוסר"]

def words : List String := paragraph2 ++ paragraph3
abbrev canForbid (theseAssets yohananView : Bool) := theseAssets || !yohananView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["כי", "פליגי", "בנכסי"]) ∧
    (canForbid true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 4 = ["נכסי", "אין", "אדם", "אוסר"]) ∧
    (canForbid false y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TheseAssetsOrMyAssets
