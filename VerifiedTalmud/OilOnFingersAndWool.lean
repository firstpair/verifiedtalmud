import VerifiedTalmud.Catalog
/-! 1:4:8. The second component records liability for the weaver applying oil to fingers and exemption for the carder applying it to wool. The first component records disappearance in both cases. The substrate distinguishes their outcomes. -/
namespace Talmud.OilOnFingersAndWool
open Catalog

def words : List String := ["שֶׁמֶן", "שֶהַגִּירְדִּי", "סָךְ", "בְּאֶצְבְּעוֹתֵיו", "חַיָיב", "בִּדְמַאי.", "מָה", "שֶׁהַסּוֹרֵק", "נוֹתֵן", "בַּצֶּמֶר", "פָּטוּר", "מִן", "הַדְּמַאי.", "מַה", "בֵּין", "זֶה", "לָזֶה.", "זֶה", "עַל", "גַּב", "גּוּפוֹ", "בָטֵל.", "וְזֶה", "עַל", "גַּב", "צֶמֶר", "הוּא", "בָטֵל."]

abbrev oil368 (onBody : Bool) := (true, onBody)

theorem textualCase  :
    ((words.drop 0).take 6 = ["שֶׁמֶן", "שֶהַגִּירְדִּי", "סָךְ", "בְּאֶצְבְּעוֹתֵיו", "חַיָיב", "בִּדְמַאי."] ∧
     (words.drop 6).take 7 = ["מָה", "שֶׁהַסּוֹרֵק", "נוֹתֵן", "בַּצֶּמֶר", "פָּטוּר", "מִן", "הַדְּמַאי."]) ∧
    ((oil368 true).2 = true ∧ (oil368 false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 11 = ["זֶה", "עַל", "גַּב", "גּוּפוֹ", "בָטֵל.", "וְזֶה", "עַל", "גַּב", "צֶמֶר", "הוּא", "בָטֵל."]) ∧
    ((oil368 true).1 = (oil368 false).1 ∧ (oil368 true).2 ≠ (oil368 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilOnFingersAndWool
