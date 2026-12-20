import VerifiedTalmud.Catalog
/-! 79b:22, 79b:23. Distinguish loss of immediate ability from absence of capacity at any time. Appending an interval of weakness cannot erase an earlier interval of capacity. This formalizes the stated distinction only. In Rav Yitzḥak bar Yosef’s report, assume a complete history. Any single positive interval, wherever it occurs, excludes the defined status. -/
namespace Talmud.TemporaryWeaknessAndPriorCapacity
open Catalog

def paragraph22 : List String := ["התם", "כחישותא", "דאתחילה", "ביה"]
def paragraph23 : List String := ["היכי", "דמי", "סריס", "חמה", "אמר", "רב", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "כל"]
def context79bp21 : List String := ["לר'", "אליעזר", "פירוקא", "דרבא", "פירכא", "היא"]
def context79bp20 : List String := ["אמר", "רבא", "אם", "כן", "אין", "לך", "אשה", "שכשרה", "ליבם", "שלא", "נעשה", "בעלה", "סריס", "חמה", "שעה", "אחת", "קודם", "למיתתו"]
def context80ap1 : List String := ["שלא", "ראה", "שעה", "אחת", "בכשרותו", "מנא", "ידעינן", "אמר", "אביי", "כל", "המטיל", "מים", "ואינו", "עושה", "כיפה"]
def words : List String := paragraph22 ++ paragraph23

def lifetime (hours : List Bool) := !(hours.contains true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context79bp21.drop 1).take 3 = ["אליעזר", "פירוקא", "דרבא"]) else
  if p = «rava» then decide ((context79bp20.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 9).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem theLastHour (prior : List Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["התם", "כחישותא", "דאתחילה", "ביה"]) ∧
    (lifetime (prior ++ [false]) = lifetime prior) := by
  refine ⟨by decide, ?_⟩
  simp [lifetime]

theorem everCapable (beforeTimes later : List Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context80ap1.drop 0).take 5 = ["שלא", "ראה", "שעה", "אחת", "בכשרותו"] ∧
     (words.drop 4).take 4 = ["היכי", "דמי", "סריס", "חמה"]) ∧
    (lifetime (beforeTimes ++ true :: later) = false) := by
  refine ⟨by decide, ?_⟩
  simp [lifetime]

end Talmud.TemporaryWeaknessAndPriorCapacity
