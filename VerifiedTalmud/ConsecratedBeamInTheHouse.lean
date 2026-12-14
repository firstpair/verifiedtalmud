import VerifiedTalmud.Catalog
/-! 20b:14–16. The flags record that he gave it to another and that he lived under it for a peruta’s worth. Shmuel limits the case to a beam laid over the skylight. Giving it away is misuse at once. -/
namespace Talmud.ConsecratedBeamInTheHouse
open Catalog

def paragraph14 : List String := ["אמר", "רב", "פפא", "הא", "דרבי", "אבהו", "לאו", "בפירוש", "אתמר", "אלא", "מכללא", "אתמר", "דתנן", "נטל", "אבן", "או", "קורה", "של", "הקדש", "הרי", "זה", "לא", "מעל"]
def paragraph15 : List String := ["נתנה", "לחבירו", "הוא", "מעל", "וחבירו", "לא", "מעל", "בנאה", "לתוך", "ביתו", "הרי", "זה", "לא", "מעל", "עד", "שידור", "תחתיה", "שוה", "פרוטה"]
def paragraph16 : List String := ["ואמר", "שמואל", "והוא", "שהניחה", "על", "פי", "ארובה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev misused (gaveAway dweltPerutaWorth : Bool) := gaveAway || dweltPerutaWorth

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 6 = ["אמר", "רב", "פפא", "הא", "דרבי", "אבהו"]) else
  if p = «rabbi-abahu» then decide ((words.drop 4).take 3 = ["דרבי", "אבהו", "לאו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 42).take 3 = ["ואמר", "שמואל", "והוא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 12 = ["בנאה", "לתוך", "ביתו", "הרי", "זה", "לא", "מעל", "עד", "שידור", "תחתיה", "שוה", "פרוטה"]) ∧
    (misused false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["נתנה", "לחבירו", "הוא", "מעל", "וחבירו", "לא", "מעל"]) ∧
    (misused true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ConsecratedBeamInTheHouse
