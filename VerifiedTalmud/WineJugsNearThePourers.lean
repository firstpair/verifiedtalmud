import VerifiedTalmud.Catalog
/-! 24b:1. The first flag marks a large jug, the second that large jugs lie alongside a small one. The pourers are Jews, so large jugs are taken to be theirs. The flags are as before. A small jug alone may have been dropped by travellers; if large jugs lie with it, it was packed with them and is the pourers’. -/
namespace Talmud.WineJugsNearThePourers
open Catalog

def words : List String := ["דשפוכאי", "ישראל", "נינהו", "וה\"מ", "ברברבי", "אבל", "זוטרי", "אימור", "מעוברי", "דרכים", "נפול", "ואי", "איכא", "רברבי", "בהדייהו", "אימור", "באברורי", "הוה", "מנחי:"]

abbrev pourersWine (isLarge largeAlongside : Bool) : Bool := isLarge || largeAlongside

theorem textualCase (w : Bool) :
    ((words.drop 0).take 3 = ["דשפוכאי", "ישראל", "נינהו"]) ∧
    (pourersWine true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 11).take 4 = ["ואי", "איכא", "רברבי", "בהדייהו"]) ∧
    (pourersWine false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WineJugsNearThePourers
