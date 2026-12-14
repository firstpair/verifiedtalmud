import VerifiedTalmud.Catalog
/-! 10:1:5. Source 0 is one’s own, 1 the community chest and 2 the daily tray. Ordinarily taking from the chest is not agreeable. The speaker, Rebbi Ḥiyya bar Ada, is left unnamed because the catalog entry for that name is the Babylonian Talmud’s. On that night the poor man takes four cups even from the daily tray. -/
namespace Talmud.FourCupsEvenFromTheTray
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חִיָיה", "בָּר", "אָדָא.", "לְפִי", "שֶׁאֵין", "עָרֵב", "לְאָדָם", "לוֹכַל", "מִן", "הַקּוּפָּה.", "וְכָאן", "אֲפִילוּ", "מִן", "הַתַּמְחוּי."]

abbrev takesFrom (source : Nat) (sederNight : Bool) : Bool := sederNight || source == 0

theorem textualCase  :
    ((words.drop 5).take 4 = ["לְפִי", "שֶׁאֵין", "עָרֵב", "לְאָדָם"]) ∧
    (takesFrom 1 false = false ∧ takesFrom 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["וְכָאן", "אֲפִילוּ", "מִן", "הַתַּמְחוּי."]) ∧
    (takesFrom 2 true = true ∧ takesFrom 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCupsEvenFromTheTray
