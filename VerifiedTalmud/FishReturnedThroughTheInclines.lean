import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 145b:13. Rabbi Ya’akov cites Rabbi Yoḥanan: all the fish returned except the kolyas ha’ispanin. The flag marks the kolyas. As Rav said: the inclines of Babylonia return the water to the spring of Eitam. The flag marks Babylonia. -/
namespace Talmud.FishReturnedThroughTheInclines
open Catalog

def words : List String := ["א\"ר", "יעקב", "א\"ר", "יוחנן", "כולן", "חזרו", "חוץ", "מקולייס", "האיספנין", "דאמר", "רב", "הני", "מדרי", "דבבל", "מהדרי", "מיא", "לעין", "עיטם", "והאי", "כיון", "דלא", "שריר", "שדריה", "לא", "מצי", "סליק"]

abbrev returned (p : Person) (kolyas : Bool) : Bool := decide (p = «rabbi-yochanan-b-napacha») && !kolyas
abbrev watersReturn (p : Person) (babylon : Bool) : Bool := decide (p = «rav») && babylon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["דאמר", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-on-returning-fish» then decide ((words.drop 1).take 1 = ["יעקב"]) else
  false

theorem textualCase (k : Bool) :
    (participant «rabbi-yaakov-on-returning-fish» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["כולן", "חזרו", "חוץ", "מקולייס", "האיספנין"]) ∧
    (returned «rabbi-yochanan-b-napacha» k = !k)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (b : Bool) :
    (participant «rabbi-yaakov-on-returning-fish» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 9 = ["דאמר", "רב", "הני", "מדרי", "דבבל", "מהדרי", "מיא", "לעין", "עיטם"]) ∧
    (watersReturn «rav» b = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FishReturnedThroughTheInclines
