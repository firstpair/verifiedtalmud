import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18b:1. The fasts of the fourth, fifth, seventh and tenth months; with peace each becomes festive, and no other month is meant. Rav Ḥana bar Bizna cites Rabbi Shimon Ḥasida; ר״ש חסידא is unambiguous. When there is peace they are joy and gladness; when there is no peace they are fasts. -/
namespace Talmud.FastsThatBecomeFestivals
open Catalog

def words : List String := ["דאמר", "רב", "חנא", "בר", "ביזנא", "אמר", "ר\"ש", "חסידא", "מאי", "דכתיב", "(זכריה", "ח,", "יט)", "כה", "אמר", "ה'", "צבאות", "צום", "הרביעי", "וצום", "החמישי", "וצום", "השביעי", "וצום", "העשירי", "יהיה", "לבית", "יהודה", "לששון", "ולשמחה", "קרי", "להו", "צום", "וקרי", "להו", "ששון", "ושמחה", "בזמן", "שיש", "שלום", "יהיו", "לששון", "ולשמחה", "אין", "שלום", "צום"]

abbrev festive (peace : Bool) (month : Nat) : Bool := peace && (month == 4 || month == 5 || month == 7 || month == 10)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chana-b-bizna» then decide ((words.drop 1).take 4 = ["רב", "חנא", "בר", "ביזנא"]) else
  if p = «rabbi-shimon-hasida» then decide ((words.drop 6).take 2 = ["ר\"ש", "חסידא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     (words.drop 17).take 8 = ["צום", "הרביעי", "וצום", "החמישי", "וצום", "השביעי", "וצום", "העשירי"]) ∧
    (festive true 4 = true ∧ festive true 5 = true ∧ festive true 7 = true ∧ festive true 10 = true ∧ festive true 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     (words.drop 43).take 3 = ["אין", "שלום", "צום"]) ∧
    (festive false 4 = false ∧ festive false 5 = false ∧ festive false 7 = false ∧ festive false 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FastsThatBecomeFestivals
