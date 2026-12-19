import VerifiedTalmud.Catalog
/-! 60b:9–13. Use four dinars to the sela. The two loans each impose one extra unit. If both parties use the same basis of valuation, a positive burden on one implies a gain to the other and conversely. One gold dinar counts as twenty-five silver dinars. The five-dinar rise in wheat is carried into an undertaking for wine the seller lacks. Test for this rabbinic example only. -/
namespace Talmud.TheTwoSidesOfAnIncrement
open Catalog

def paragraph9 : List String := ["איזהו", "נשך", "המלוה", "סלע", "בה'", "דינרין", "סאתים", "חטין", "בשלש", "אסור", "מפני", "שהוא", "נושך"]
def paragraph10 : List String := ["ואיזהו", "תרבית", "המרבה", "בפירות", "כיצד", "לקח", "הימנו", "חטין", "בדינר", "זהב", "הכור", "וכן", "השער", "עמדו", "חטין", "בל'", "דינרין"]
def paragraph11 : List String := ["אמר", "לו", "תן", "לי", "חטיי", "שאני", "רוצה", "למוכרן", "וליקח", "בהן", "יין", "אמר", "לו", "הרי", "חטיך", "עשויות", "עלי", "בשלשים", "והרי", "לך", "אצלי", "בהן", "יין", "ויין", "אין", "לו:"]
def paragraph12 : List String := ["גמ׳", "מדשביק", "לריבית", "דאורייתא", "וקא", "מפרש", "דרבנן", "מכלל", "דאורייתא", "דנשך", "ותרבית", "חדא", "מלתא", "היא", "והא", "קראי", "כתיבי", "נשך", "כסף", "וריבית", "אוכל"]
def paragraph13 : List String := ["ותיסברא", "דאיכא", "נשך", "בלא", "תרבית", "ותרבית", "בלא", "נשך", "נשך", "בלא", "תרבית", "היכי", "דמי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def shortage (advanced repaid : Nat) := repaid - advanced
def excess (advanced repaid : Nat) := advanced < repaid
def substituted (cost current : Nat) (wineInHand : Bool) := decide (cost < current) && !wineInHand

theorem textualCase (initial due : Nat) :
    ((words.drop 2).take 7 = ["המלוה", "סלע", "בה'", "דינרין", "סאתים", "חטין", "בשלש"] ∧
     (words.drop 64).take 6 = ["דאורייתא", "דנשך", "ותרבית", "חדא", "מלתא", "היא"] ∧
     (words.drop 79).take 6 = ["נשך", "בלא", "תרבית", "ותרבית", "בלא", "נשך"]) ∧
    (shortage 4 5 = 1 ∧ shortage 2 3 = 1 ∧ (0 < shortage initial due ↔ excess initial due)) := by
  refine ⟨by decide, ?_⟩
  unfold shortage excess
  omega

theorem consequence  :
    ((words.drop 14).take 3 = ["תרבית", "המרבה", "בפירות"] ∧
     (words.drop 21).take 9 = ["בדינר", "זהב", "הכור", "וכן", "השער", "עמדו", "חטין", "בל'", "דינרין"] ∧
     (words.drop 43).take 13 = ["הרי", "חטיך", "עשויות", "עלי", "בשלשים", "והרי", "לך", "אצלי", "בהן", "יין", "ויין", "אין", "לו:"] ∧
     (words.drop 60).take 3 = ["וקא", "מפרש", "דרבנן"]) ∧
    (30 - 25 = 5 ∧ substituted 25 30 false = true ∧ substituted 25 30 true = false ∧ substituted 25 25 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoSidesOfAnIncrement
