import VerifiedTalmud.Catalog
/-! 38b:11–14. The first flag marks the view that it keeps its status. The second marks the alternative that the blessing after it was “Who creates many living things.” Bitter herbs need the taste as well as the status. The Rav Yitzḥak bar Shmuel who raises the objection is not linked. -/
namespace Talmud.BoiledVegetablesAndBitterHerbs
open Catalog

def paragraph11 : List String := ["ועוד", "אמר", "ר'", "חייא", "בר", "אבא", "אני", "ראיתי", "את", "ר'", "יוחנן", "שאכל", "זית", "מליח", "ובריך", "עליו", "תחלה", "וסוף", "אי", "אמרת", "בשלמא", "שלקות", "במילתייהו", "קיימי", "בתחלה", "מברך", "עליו", "בורא", "פרי", "העץ", "ולבסוף", "מברך", "עליו", "ברכה", "אחת", "מעין", "שלש", "אלא", "אי", "אמרת", "שלקות", "לאו", "במילתייהו", "קיימי", "בשלמא", "בתחלה", "מברך", "עליו", "שהכל", "נהיה", "בדברו", "אלא", "לבסוף", "מאי", "מברך"]
def paragraph12 : List String := ["דילמא", "בורא", "נפשות", "רבות", "וחסרונן", "על", "כל", "מה", "שברא"]
def paragraph13 : List String := ["מתיב", "רב", "יצחק", "בר", "שמואל", "ירקות", "שאדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח", "יוצא", "בהן", "ובקלח", "שלהן", "אבל", "לא", "כבושין", "ולא", "שלוקין", "ולא", "מבושלין", "ואי", "ס\"ד", "במילתייהו", "קאי", "שלוקין", "אמאי", "לא"]
def paragraph14 : List String := ["שאני", "התם", "דבעינן", "טעם", "מרור", "וליכא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev afterBlessing (keepsStatus manyLivingThings : Bool) := keepsStatus || manyLivingThings
abbrev fitForMaror (stillTheVegetable bitterTaste : Bool) := stillTheVegetable && bitterTaste

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 3).take 5 = ["חייא", "בר", "אבא", "אני", "ראיתי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 4 = ["יוחנן", "שאכל", "זית", "מליח"]) else
  false

theorem textualCase (k n : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 4 = ["דילמא", "בורא", "נפשות", "רבות"]) ∧
    (afterBlessing k n = false ↔ (k = false ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases n <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 96).take 4 = ["דבעינן", "טעם", "מרור", "וליכא"]) ∧
    (fitForMaror s t = true ↔ (s = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.BoiledVegetablesAndBitterHerbs
