import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96a:4–6. The enhancement passes to the buyer or heir with the item. The first flag says he enhanced it, the second that he transferred it. The enactment that pays for enhancement was made for Jews; shall we enact for a gentile? The first flag says the enactment is for a Jew, the second that the improver was a gentile. Ravina, the colleague of Rav Aḥa of Difti, is ravina-(i), identification assumed. -/
namespace Talmud.EnhancementSoldWithTheItem
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "גזל", "והשביח", "ומכר", "וגזל", "והשביח", "והוריש", "מה", "שהשביח", "מכר", "מה", "שהשביח", "הוריש:"]
def paragraph5 : List String := ["בעי", "רבא", "השביח", "לוקח", "מהו", "בתר", "דבעיא", "הדר", "פשטה", "מה", "מכר", "ראשון", "לשני", "כל", "זכות", "שתבא", "לידו:"]
def paragraph6 : List String := ["בעי", "רבא", "השביח", "עובד", "כוכבים", "מהו", "א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "תקנתא", "לעובד", "כוכבים", "ניקו", "ונעבוד", "אמר", "ליה", "לא", "צריכא", "כגון", "דזבניה", "לישראל", "סוף", "סוף", "הבא", "מחמת", "עובד", "כוכבים", "הרי", "הוא", "כעובד", "כוכבים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev improvementPasses (improved transferred : Bool) : Bool := improved && transferred
abbrev enactment (forJew improverGentile : Bool) : Bool := forJew && !improverGentile

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "גזל"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 38).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 40).take 2 = ["מדפתי", "לרבינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 6 = ["גזל", "והשביח", "ומכר", "וגזל", "והשביח", "והוריש"]) ∧
    (improvementPasses true true = true ∧ improvementPasses false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (j : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 42).take 5 = ["תקנתא", "לעובד", "כוכבים", "ניקו", "ונעבוד"]) ∧
    (enactment true false = true ∧ enactment j true = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.EnhancementSoldWithTheItem
