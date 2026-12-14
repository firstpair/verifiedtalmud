import VerifiedTalmud.Catalog
/-! 33b:4. The first flag selects the view of Rav Naḥman and Rav Yehuda, who prohibit; false selects Rava’s, who permits. The second records a vessel bought from a gentile. The flags record that wine was put in and that this was done regularly. He treated the event as a mere chance. Ravina and Rav Ḥiyya son of Rav Yitzḥak are not linked. -/
namespace Talmud.BeerInTheGentileVessel
open Catalog

def words : List String := ["איבעיא", "להו", "מהו", "ליתן", "לתוכו", "שכר", "רב", "נחמן", "ורב", "יהודה", "אסרי", "ורבא", "שרי", "רבינא", "שרא", "ליה", "לרב", "חייא", "בריה", "דרב", "יצחק", "למירמא", "ביה", "שכרא", "אזל", "רמא", "ביה", "חמרא", "ואפילו", "הכי", "לא", "חש", "לה", "למילתא", "אמר", "אקראי", "בעלמא", "הוא"]

abbrev beerAllowed (strictView gentileVessel : Bool) := !(strictView && gentileVessel)
abbrev concern (winePutIn regularly : Bool) := winePutIn && regularly

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["רב", "נחמן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["ורב", "יהודה"]) else
  if p = «rava» then decide ((words.drop 11).take 2 = ["ורבא", "שרי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["מהו", "ליתן", "לתוכו", "שכר"]) ∧
    (beerAllowed false g = true ∧ (beerAllowed true g = true ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (w r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 3 = ["אקראי", "בעלמא", "הוא"]) ∧
    (concern w r = true ↔ w = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.BeerInTheGentileVessel
