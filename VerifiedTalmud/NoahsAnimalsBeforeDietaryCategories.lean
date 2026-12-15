import VerifiedTalmud.Catalog
/-! 116a:9. Rabbi Shmuel bar Naḥmani reports Rabbi Yonatan’s answer. The pair records transmitter then source. Those not used in wrongdoing. The later dietary classification does not determine this particular reading. -/
namespace Talmud.NoahsAnimalsBeforeDietaryCategories
open Catalog

def words : List String := ["טהורין", "אבל", "לא", "טמאין:", "ומי", "הוו", "טמאין", "וטהורין", "בההיא", "שעתא", "א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מאותן", "שלא", "נעבדה", "בהן", "עבירה"]

abbrev transmission : Person × Person := («rabbi-shmuel-b-nahmani»,«rabbi-yonatan»)
abbrev eligible (usedInSin : Bool) (_laterClassification : Bool) := !usedInSin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 11).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 15).take 1 = ["יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 10).take 6 = ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן"]) ∧
    (transmission = («rabbi-shmuel-b-nahmani»,«rabbi-yonatan»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u c : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 16).take 5 = ["מאותן", "שלא", "נעבדה", "בהן", "עבירה"]) ∧
    (eligible u c = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> decide

end Talmud.NoahsAnimalsBeforeDietaryCategories
