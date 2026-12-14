import VerifiedTalmud.Catalog
/-! 11a:6–7. Each flag says whether that sage read “new” literally. One of them did; the paragraph does not say which. The one who spoke first to his people is the first named in the verse of the frogs. -/
namespace Talmud.NewKingOrNewDecrees
open Catalog

def paragraph6 : List String := ["(שמות", "א,", "ח)", "ויקם", "מלך", "חדש", "וגו'", "רב", "ושמואל", "חד", "אמר", "חדש", "ממש", "וחד", "אמר", "שנתחדשו", "גזירותיו", "מאן", "דאמר", "חדש", "ממש", "דכתיב", "חדש", "ומאן", "דאמר", "שנתחדשו", "גזירותיו", "דלא", "כתיב", "וימת", "וימלוך", "(שמות", "א,", "ח)", "אשר", "לא", "ידע", "את", "יוסף", "דהוה", "דמי", "כמאן", "דלא", "ידע", "ליה", "כלל"]
def paragraph7 : List String := ["(שמות", "א,", "ט)", "ויאמר", "אל", "עמו", "הנה", "עם", "בני", "ישראל", "תנא", "הוא", "התחיל", "בעצה", "תחילה", "לפיכך", "לקה", "תחילה", "הוא", "התחיל", "בעצה", "תחילה", "דכתיב", "ויאמר", "אל", "עמו", "לפיכך", "לקה", "תחילה", "כדכתיב", "(שמות", "ז,", "כט)", "ובכה", "ובעמך", "ובכל", "עבדיך"]

def words : List String := paragraph6 ++ paragraph7
abbrev fits (a b : Bool) := a != b
abbrev measure (advisedFirst struckFirst : Bool) := advisedFirst == struckFirst

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 3 = ["ושמואל", "חד", "אמר"]) else
  if p = «joseph» then decide ((words.drop 36).take 3 = ["ידע", "את", "יוסף"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 9).take 4 = ["חד", "אמר", "חדש", "ממש"] ∧
     (words.drop 13).take 4 = ["וחד", "אמר", "שנתחדשו", "גזירותיו"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 57).take 7 = ["הוא", "התחיל", "בעצה", "תחילה", "לפיכך", "לקה", "תחילה"]) ∧
    (measure a s = true ↔ a = s) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.NewKingOrNewDecrees
