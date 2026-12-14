import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39a:14. The first flag marks that the head of the house is a ḥaver, Rav Amram the Pious; the second that the purchase was from his household rather than from him. The first flag marks a tradition already in hand; the second that the question was asked. Rav Yosef had no tradition. -/
namespace Talmud.SkyBlueDyeFromAmramsHousehold
open Catalog

def words : List String := ["רב", "הונא", "בר", "מניומי", "זבן", "תכילתא", "מאנשי", "דביתיה", "דרב", "עמרם", "חסידא", "אתא", "לקמיה", "דרב", "יוסף", "לא", "הוה", "בידיה"]

abbrev fromHaverHousehold (haverHead boughtFromHousehold : Bool) := haverHead && boughtFromHousehold
abbrev ruledAtOnce (heardRuling asked : Bool) := heardRuling && asked

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-minyumi» then decide ((words.drop 0).take 4 = ["רב", "הונא", "בר", "מניומי"]) else
  if p = «rav-amram-the-pious» then decide ((words.drop 9).take 2 = ["עמרם", "חסידא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 14).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-minyumi» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 7 = ["זבן", "תכילתא", "מאנשי", "דביתיה", "דרב", "עמרם", "חסידא"]) ∧
    (fromHaverHousehold true true = true ∧ fromHaverHousehold true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-minyumi» = true ∧
     inPassage «rav-amram-the-pious» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 3 = ["לא", "הוה", "בידיה"]) ∧
    (ruledAtOnce false true = false ∧ ruledAtOnce true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkyBlueDyeFromAmramsHousehold
