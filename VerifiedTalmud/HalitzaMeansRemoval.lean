import VerifiedTalmud.Catalog
/-! 102b:8–9. Rav Kahana, who asks Shmuel, has namesakes and is not modeled. The second flag is the rival reading as girding for war. The rival reading falls away, so the result follows the first flag alone. -/
namespace Talmud.HalitzaMeansRemoval
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רב", "כהנא", "לשמואל", "ממאי", "דהאי", "וחלצה", "נעלו", "מעל", "רגלו", "מישלף", "הוא", "דכתיב", "(ויקרא", "יד,", "מ)", "וחלצו", "את", "האבנים", "אשר", "בהן", "הנגע"]
def paragraph9 : List String := ["ואימא", "זרוזי", "הוא", "דכתיב", "(במדבר", "לא,", "ג)", "החלצו", "מאתכם", "אנשים", "לצבא", "התם", "נמי", "שלופי", "מביתא", "לקרבא"]

def words : List String := paragraph8 ++ paragraph9
abbrev readAsRemoval (stoneVerse rivalReading : Bool) := stoneVerse && !rivalReading

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["לשמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 6 = ["וחלצו", "את", "האבנים", "אשר", "בהן", "הנגע"]) ∧
    (readAsRemoval true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 5 = ["התם", "נמי", "שלופי", "מביתא", "לקרבא"]) ∧
    (readAsRemoval s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HalitzaMeansRemoval
