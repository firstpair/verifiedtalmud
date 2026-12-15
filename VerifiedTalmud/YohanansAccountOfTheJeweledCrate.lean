import VerifiedTalmud.Catalog
/-! 74a:8. Extract the words for precious stones and pearls set in the crate. The check concerns the reported description. The surrounding fish are named at the end of the encircling clause. The final verb begins the next action without naming its subject here. -/
namespace Talmud.YohanansAccountOfTheJeweledCrate
open Catalog

def words : List String := ["רבי", "יוחנן", "משתעי", "זימנא", "חדא", "הוה", "קא", "אזלינן", "בספינתא", "וחזינן", "ההיא", "קרטליתא", "דהוו", "קא", "מקבעי", "בה", "אבנים", "טובות", "ומרגליות", "והדרי", "לה", "מיני", "דכוורי", "דמקרי", "כרשא", "נחית"]

abbrev contentsDescription := (words.drop 16).take 3
abbrev encircling := (words.drop 19).take 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["רבי", "יוחנן", "משתעי"] ∧
     (words.drop 11).take 8 = ["קרטליתא", "דהוו", "קא", "מקבעי", "בה", "אבנים", "טובות", "ומרגליות"]) ∧
    (contentsDescription = ["אבנים","טובות","ומרגליות"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 7 = ["והדרי", "לה", "מיני", "דכוורי", "דמקרי", "כרשא", "נחית"]) ∧
    (encircling.getLast? = some "כרשא" ∧ words.drop 25 = ["נחית"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohanansAccountOfTheJeweledCrate
