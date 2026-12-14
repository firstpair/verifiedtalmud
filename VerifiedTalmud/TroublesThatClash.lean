import VerifiedTalmud.Catalog
/-! 5a:16–18. The remedy for one sting harms the other, so the two together cannot be treated. Both marks of the verse are required. Rav Bardela bar Tavyumei, who reports it, has no catalog entry. -/
namespace Talmud.TroublesThatClash
open Catalog

def paragraph16 : List String := ["מאי", "רעות", "וצרות", "אמר", "רב", "רעות", "שנעשות", "צרות", "זו", "לזו", "כגון", "זיבורא", "ועקרבא"]
def paragraph17 : List String := ["ושמואל", "אמר", "זה", "הממציא", "לו", "מעות", "לעני", "בשעת", "דוחקו", "אמר", "רבא", "היינו", "דאמרי", "אינשי", "זוזא", "לעללא", "לא", "שכיחא", "לתליתא", "שכיח"]
def paragraph18 : List String := ["(דברים", "לא,", "יז)", "וחרה", "אפי", "בו", "ביום", "ההוא", "ועזבתים", "והסתרתי", "פני", "מהם", "אמר", "רב", "ברדלא", "בר", "טביומי", "אמר", "רב", "כל", "שאינו", "בהסתר", "פנים", "אינו", "מהם", "כל", "שאינו", "בוהיה", "לאכול"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev treatable (hornet scorpion : Bool) := !(hornet && scorpion)
abbrev ofThem (hiddenFace devoured : Bool) := hiddenFace && devoured

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "רעות"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["ושמואל", "אמר"]) else
  if p = «rava» then decide ((words.drop 22).take 3 = ["אמר", "רבא", "היינו"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 8 = ["רעות", "שנעשות", "צרות", "זו", "לזו", "כגון", "זיבורא", "ועקרבא"]) ∧
    (treatable h s = false ↔ h = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["כל", "שאינו", "בהסתר", "פנים", "אינו", "מהם"]) ∧
    (ofThem h d = true ↔ h = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.TroublesThatClash
