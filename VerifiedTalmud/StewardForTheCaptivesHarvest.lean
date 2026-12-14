import VerifiedTalmud.Catalog
/-! 39a:9. The flags mark a captive owner and a crop that is ready to harvest. Manager 1 is a steward and 2 is a relative; a steward is kept only for orphans, not for adults. -/
namespace Talmud.StewardForTheCaptivesHarvest
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "שבוי", "שנשבה", "והניח", "קמה", "לקצור", "ענבים", "לבצור", "תמרים", "לגדור", "זיתים", "למסוק", "בית", "דין", "יורדין", "לנכסיו", "ומעמידין", "אפוטרופוס", "וקוצר", "ובוצר", "וגודר", "ומוסק", "ואח\"כ", "מורידין", "קרוב", "לנכסיו", "ולוקים", "אפוטרופא", "לעולם", "אפוטרופא", "לדיקנני", "לא", "מוקמינן:"]

abbrev stewardFirst (captive ripeCrop : Bool) : Bool := captive && ripeCrop
abbrev manager (harvestPending orphanOwner : Bool) : Nat := if harvestPending || orphanOwner then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 6 = ["בית", "דין", "יורדין", "לנכסיו", "ומעמידין", "אפוטרופוס"]) ∧
    (stewardFirst true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 4 = ["לעולם", "אפוטרופא", "לדיקנני", "לא"]) ∧
    (manager h false = 1 ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StewardForTheCaptivesHarvest
