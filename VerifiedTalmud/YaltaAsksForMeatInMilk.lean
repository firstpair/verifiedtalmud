import VerifiedTalmud.Catalog
/-! 109b:12–15. Two pairs come first (blood and liver, a menstruating woman and blood of purity), then three of foods and three of women, eight in all. The first flag marks cooking in a pot and the second that the udder was torn open. The mishna’s requirement to tear it applies to the pot. -/
namespace Talmud.YaltaAsksForMeatInMilk
open Catalog

def paragraph12 : List String := ["אמרה", "ליה", "ילתא", "לרב", "נחמן", "מכדי", "כל", "דאסר", "לן", "רחמנא", "שרא", "לן", "כוותיה", "אסר", "לן", "דמא", "שרא", "לן", "כבדא", "נדה", "דם", "טוהר"]
def paragraph13 : List String := ["חלב", "בהמה", "חלב", "חיה", "חזיר", "מוחא", "דשיבוטא", "גירותא", "לישנא", "דכורא"]
def paragraph14 : List String := ["אשת", "איש", "גרושה", "בחיי", "בעלה", "אשת", "אח", "יבמה", "כותית", "יפת", "תאר", "בעינן", "למיכל", "בשרא", "בחלבא"]
def paragraph15 : List String := ["אמר", "להו", "רב", "נחמן", "לטבחי", "זויקו", "לה", "כחלי", "והאנן", "תנן", "קורעו", "ההוא", "לקדרה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev udderOk (pot torn : Bool) := !pot || torn

def inPassage (p : Person) : Bool :=
  if p = «yalta» then decide ((words.drop 2).take 1 = ["ילתא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «yalta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 10 = ["חלב", "בהמה", "חלב", "חיה", "חזיר", "מוחא", "דשיבוטא", "גירותא", "לישנא", "דכורא"]) ∧
    (a = 2 → b = 3 → c = 3 → a + b + c = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p t : Bool) :
    (inPassage «yalta» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 52).take 8 = ["זויקו", "לה", "כחלי", "והאנן", "תנן", "קורעו", "ההוא", "לקדרה"]) ∧
    (udderOk p t = false ↔ p = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.YaltaAsksForMeatInMilk
