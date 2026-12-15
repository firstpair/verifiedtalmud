import VerifiedTalmud.Catalog
/-! 121b:18. She comes to Abaye after overhearing the claim. The pair records the judge and any decision reported in this paragraph. Abaye defers. Neither permission nor refusal is recorded at this point. A Boolean represents a determinate ruling. -/
namespace Talmud.AbayeDefersTheWifesInquiry
open Catalog

def words : List String := ["ההוא", "עובד", "כוכבים", "דהוה", "קאמר", "ליה", "לישראל", "קטול", "אספסתא", "ושדי", "לחיואי", "בשבתא", "ואי", "לא", "קטילנא", "לך", "כדקטילנא", "לפלוני", "בר", "ישראל", "דאמרי", "ליה", "בשיל", "לי", "קדירה", "בשבת", "ולא", "בשיל", "לי", "וקטילתיה", "שמעה", "דביתהו", "ואתאי", "לקמיה", "דאביי", "שהיתא"]

abbrev hearing : Person × Option Bool := («abaye»,none)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 34).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 30).take 5 = ["שמעה", "דביתהו", "ואתאי", "לקמיה", "דאביי"]) ∧
    (hearing.1 = «abaye» ∧ words.getLast? = some "שהיתא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (ruling : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 33).take 3 = ["לקמיה", "דאביי", "שהיתא"]) ∧
    (hearing.2 ≠ some ruling) := by
  refine ⟨by decide, ?_⟩
  cases ruling <;> decide

end Talmud.AbayeDefersTheWifesInquiry
