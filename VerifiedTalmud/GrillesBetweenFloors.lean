import VerifiedTalmud.Catalog
/-! 125b:8. In the teaching Rava cites from Yosei, either material is installed as a partition. The model tracks transmission through that route alone. With a source present, neither of the two listed barriers can intervene if this route transmits impurity. -/
namespace Talmud.GrillesBetweenFloors
open Catalog

def words : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתנן", "ר'", "יוסי", "אומר", "חבילי", "מטה", "וסריגי", "חלונות", "חוצצין", "בין", "הבית", "לעלייה", "שלא", "להכניס", "טומאה", "לצד", "שני"]

abbrev crosses (source bundles grille : Bool) := source && !(bundles || grille)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 5 = ["חבילי", "מטה", "וסריגי", "חלונות", "חוצצין"]) ∧
    (crosses s true false = crosses s false true ∧ crosses s true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 8 = ["בין", "הבית", "לעלייה", "שלא", "להכניס", "טומאה", "לצד", "שני"]) ∧
    (crosses true b g = true → b = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.GrillesBetweenFloors
