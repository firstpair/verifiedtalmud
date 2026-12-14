import VerifiedTalmud.Catalog
/-! 91a:7–8. The first flag marks residents who made an eruv and the second Rav’s view. Rav fears that vessels kept in the houses would be carried out. Rabbi Shimon appears only as an abbreviation and is not linked. They follow Rabbi Shimon whether or not an eruv was made. -/
namespace Talmud.RoofsCourtyardsAndEnclosures
open Catalog

def paragraph7 : List String := ["אמר", "רב", "הלכה", "כר\"ש", "והוא", "שלא", "עירבו", "אבל", "עירבו", "לא", "דגזרינן", "דילמא", "אתי", "לאפוקי", "מאני", "דבתים", "לחצר"]
def paragraph8 : List String := ["ושמואל", "אמר", "בין", "עירבו", "בין", "שלא", "עירבו", "וכן", "אמר", "ר'", "יוחנן", "מי", "לחשך", "בין", "עירבו", "ובין", "שלא", "עירבו"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayMove (merged ravView : Bool) := !(merged && ravView)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["והוא", "שלא", "עירבו", "אבל", "עירבו", "לא"]) ∧
    (mayMove m r = false ↔ m = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 5 = ["בין", "עירבו", "בין", "שלא", "עירבו"]) ∧
    (mayMove m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RoofsCourtyardsAndEnclosures
