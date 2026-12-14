import VerifiedTalmud.Catalog
/-! 116a:15–16. The first flag marks fowl, the second a place that follows Rabbi Yosei HaGelili. Without that view fowl in milk is forbidden. Only fowl, which has no mother’s milk, where his view is followed. Rabbi Yehuda ben Beteira, whose locale it was, is not named because two sages bear the name. -/
namespace Talmud.PeacockHeadInMilk
open Catalog

def paragraph15 : List String := ["לוי", "איקלע", "לבי", "יוסף", "רישבא", "אייתו", "לקמיה", "רישא", "דטיוסא", "בחלבא", "ולא", "אמר", "להו", "ולא", "מידי", "כי", "אתא", "לקמיה", "דרבי", "אמר", "ליה", "אמאי", "לא", "תשמתינהו"]
def paragraph16 : List String := ["אמר", "ליה", "אתריה", "דרבי", "יהודה", "בן", "בתירא", "הוא", "ואמינא", "דרש", "להו", "כרבי", "יוסי", "הגלילי", "דאמר", "יצא", "עוף", "שאין", "לו", "חלב", "אם:"]

def words : List String := paragraph15 ++ paragraph16
abbrev forbidden (fowl followsGalilean : Bool) := !(fowl && followsGalilean)

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 2 = ["לוי", "איקלע"]) else
  if p = «yosef-the-bird-hunter» then decide ((words.drop 3).take 2 = ["יוסף", "רישבא"]) else
  if p = «rabi» then decide ((words.drop 17).take 3 = ["לקמיה", "דרבי", "אמר"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 35).take 3 = ["כרבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «yosef-the-bird-hunter» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 21).take 3 = ["אמאי", "לא", "תשמתינהו"]) ∧
    (forbidden true g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «yosef-the-bird-hunter» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 39).take 5 = ["יצא", "עוף", "שאין", "לו", "חלב"]) ∧
    (forbidden b true = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PeacockHeadInMilk
