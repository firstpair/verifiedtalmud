import VerifiedTalmud.Catalog
/-! 60b:15–16. The flags mark an upper field and the view of Rav. Rav lets the lower fields drink first, Shmuel the upper; Rav Shimi bar Ashi told each side the view that favoured the other, and Abaye said he had acted as two. The flags mark a weakened river and drying fruit for those upstream. To the first complaint Abaye said: dig a little more with them (1); when the fruit was drying he told them to leave (2). -/
namespace Talmud.WaterFirstToUpperOrLowerFields
open Catalog

def paragraph15 : List String := ["אזל", "לעילאי", "אמר", "להו", "תתאי", "שתו", "מיא", "ברישא", "אזל", "לתתאי", "אמר", "להו", "עילאי", "שתו", "מיא", "ברישא", "אדהכי", "סכר", "מיסכר", "ואשקי", "כי", "אתא", "לקמיה", "דאביי", "אמר", "ליה", "כבי", "תרי", "עבדת", "לי", "ולא", "טעמינהו", "אביי", "לפירי", "דההיא", "שתא"]
def paragraph16 : List String := ["הנהו", "בני", "בי", "חרמך", "דאזול", "כרו", "ברישא", "דשנוותא", "ואהדרוה", "ושדיוה", "בשילהי", "נהרא", "אתו", "עילאי", "לקמיה", "דאביי", "אמרו", "ליה", "קא", "מתקיל", "לנהרין", "אמר", "להו", "כרו", "בהדייהו", "טפי", "פורתא", "אמרו", "ליה", "קא", "יבשי", "פירין", "אמר", "להו", "זילו", "סליקו", "נפשייכו", "מהתם:"]

def words : List String := paragraph15 ++ paragraph16
abbrev drinksFirst (upper followsRav : Bool) : Bool := if followsRav then !upper else upper
abbrev remedy (riverWeakened fruitsDry : Bool) : Nat := if fruitsDry then 2 else if riverWeakened then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 1 = ["דאביי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 4 = ["תתאי", "שתו", "מיא", "ברישא"]) ∧
    (drinksFirst u true = !u ∧ drinksFirst u false = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 70).take 3 = ["זילו", "סליקו", "נפשייכו"]) ∧
    (remedy w true = 2 ∧ remedy true false = 1 ∧ remedy false false = 0) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WaterFirstToUpperOrLowerFields
