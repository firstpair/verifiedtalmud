import VerifiedTalmud.Catalog
/-! 5b:1. The first flag marks gifts sent in secret to the house of King Shapur, the second that the Sages set their eyes on him. Without the Sages’ gaze, Rava’s protection from the authorities follows his secret gifts. The flags are as before. Even so the Sages set their eyes on him, and the house of King Shapur seized him: once their gaze rests on him, no gift protects him. -/
namespace Talmud.RavasSecretGiftsToShapur
open Catalog

def words : List String := ["אינו", "מהם", "אמרו", "ליה", "רבנן", "לרבא", "מר", "לא", "בהסתר", "פנים", "איתיה", "ולא", "בוהיה", "לאכול", "איתיה", "אמר", "להו", "מי", "ידעיתו", "כמה", "משדרנא", "בצנעא", "בי", "שבור", "מלכא", "אפי'", "הכי", "יהבו", "ביה", "רבנן", "עינייהו", "אדהכי", "שדור", "דבי", "שבור", "מלכא", "וגרבוהו", "אמר", "היינו", "דתניא", "אמר", "רבן", "שמעון", "בן", "גמליאל", "כל", "מקום", "שנתנו", "חכמים", "עיניהם", "או", "מיתה", "או", "עוני"]

abbrev shielded (secretGifts sagesGaze : Bool) : Bool := secretGifts && !sagesGaze

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  if p = «king-shapur» then decide ((words.drop 23).take 2 = ["שבור", "מלכא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-shapur» = true ∧
     (words.drop 19).take 6 = ["כמה", "משדרנא", "בצנעא", "בי", "שבור", "מלכא"]) ∧
    (shielded g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-shapur» = true ∧
     (words.drop 27).take 4 = ["יהבו", "ביה", "רבנן", "עינייהו"]) ∧
    (shielded g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RavasSecretGiftsToShapur
