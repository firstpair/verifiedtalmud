import VerifiedTalmud.Catalog
import VerifiedTalmud.AllFourOutcomesForStackedBooths
/-! 10a:3, 10a:15. Reuse the preceding calculation for two roofs within the limit. Requiring both to be independently fit would change the lower judgment exactly in this case. Hold the ordinary covering fit. The prohibition on using decorations can describe side sheets. A dispute about permitting a decorative sheet under the roof becomes visible only away from the side. -/
namespace Talmud.CoveringOrDecoration
open Catalog

def paragraph3 : List String := ["פשיטא", "תחתונה", "כשרה", "ועליונה", "פסולה", "איצטריכא", "ליה", "מ\"ד", "ניגזר", "דילמא", "מצטרף", "סכך", "פסול", "בהדי", "סכך", "כשר", "קמ\"ל"]
def paragraph15 : List String := ["לימא", "מסייע", "ליה", "סיככה", "כהלכתה", "ועיטרה", "בקרמין", "ובסדינין", "המצוירין", "ותלה", "בה", "אגוזין", "שקדים", "אפרסקין", "ורמונים", "פרכילי", "ענבים", "ועטרות", "של", "שבולין", "יינות", "שמנים", "וסלתות", "אסור", "להסתפק", "מהן"]
def context10ap1 : List String := ["היכי", "דמי", "כגון", "שהתחתונה", "צלתה", "מרובה", "מחמתה", "ועליונה", "חמתה", "מרובה", "מצלתה", "וקיימי", "תרוייהו", "בתוך", "עשרים"]
def context10ap14 : List String := ["גמ׳", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "מפני", "הנשר", "אבל", "לנאותה", "כשרה", "פשיטא", "מפני", "הנשר", "תנן", "מ\"ד", "הוא", "הדין", "דאפילו", "לנאותה", "והאי", "דקתני", "מפני", "הנשר", "אורחא", "דמילתא", "קתני", "קמ\"ל"]
def context10bp1 : List String := ["עד", "מוצאי", "יום", "טוב", "האחרון", "של", "חג", "ואם", "התנה", "עליהם", "הכל", "לפי", "תנאו", "דלמא", "מן", "הצד"]
def words : List String := paragraph3 ++ paragraph15

open AllFourOutcomesForStackedBooths
def sheet (lenient side decoration : Bool) := side || (lenient && decoration)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context10ap14.drop 1).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem noCombination (l u : Bool) :
    ((context10ap1.drop 11).take 4 = ["וקיימי", "תרוייהו", "בתוך", "עשרים"] ∧
     (words.drop 1).take 4 = ["תחתונה", "כשרה", "ועליונה", "פסולה"] ∧
     (words.drop 7).take 10 = ["מ\"ד", "ניגזר", "דילמא", "מצטרף", "סכך", "פסול", "בהדי", "סכך", "כשר", "קמ\"ל"]) ∧
    (((stacked l u true).1 && (stacked l u true).2) ≠ (stacked l u true).1 ↔ l = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem positionOfTheSheet (side d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context10ap14.drop 9).take 3 = ["אבל", "לנאותה", "כשרה"] ∧
     (context10bp1.drop 7).take 9 = ["ואם", "התנה", "עליהם", "הכל", "לפי", "תנאו", "דלמא", "מן", "הצד"] ∧
     (words.drop 20).take 6 = ["סיככה", "כהלכתה", "ועיטרה", "בקרמין", "ובסדינין", "המצוירין"] ∧
     (words.drop 40).take 3 = ["אסור", "להסתפק", "מהן"]) ∧
    (sheet true side d ≠ sheet false side d ↔ side = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases side <;> cases d <;> decide

end Talmud.CoveringOrDecoration
