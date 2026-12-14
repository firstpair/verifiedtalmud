import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41b:1–2. View 1 is the statement that a fever once in thirty days is like an antidote; view 2 is Rav Naḥman bar Yitzḥak’s, who prefers neither the fever nor the antidote. Rabbi Yonatan, written here with an abbreviated title, and Rav Yosef describe it as barley in two forms; Abaye says each needs cooking as long as beef. The first flag is that long cooking. -/
namespace Talmud.FeverOnceInThirtyDaysAndArsan
open Catalog

def paragraph1 : List String := ["כחיזרא", "לדיקלי", "חד", "לתלתין", "יומין", "וכי", "תירייקי", "לגופא", "רב", "נחמן", "בר", "יצחק", "אמר", "לא", "היא", "ולא", "תירייקה"]
def paragraph2 : List String := ["אמר", "רבה", "בר", "יונתן", "אמר", "רב", "יחיאל", "ערסן", "יפה", "לחולה", "לרפואתו", "מאי", "ערסן", "אמר", "ר'", "יונתן", "חושלא", "דשערי", "עתיקתא", "דריש", "נפיא", "אמר", "אביי", "בעיין", "בישולא", "כעין", "בישרא", "דתורא", "רב", "יוסף", "אמר", "סמידי", "דשערי", "עתיקתא", "דריש", "נפיא", "אמר", "אביי", "בעיין", "בישולא", "כבשרא", "דתורא"]

def words : List String := paragraph1 ++ paragraph2
abbrev feverHelps (view : Nat) (oncePerThirtyDays : Bool) := decide (view = 1) && oncePerThirtyDays
abbrev arsanHeals (cookedLikeBeef barley : Bool) := cookedLikeBeef && barley

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 8).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbah-b-yonatan» then decide ((words.drop 18).take 3 = ["רבה", "בר", "יונתן"]) else
  if p = «rav-yehiel» then decide ((words.drop 22).take 2 = ["רב", "יחיאל"]) else
  if p = «abaye» then decide ((words.drop 39).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 45).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-yonatan» = true ∧
     inPassage «rav-yehiel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 6 = ["חד", "לתלתין", "יומין", "וכי", "תירייקי", "לגופא"]) ∧
    (feverHelps 1 true = true ∧ feverHelps 1 false = false ∧ feverHelps 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-yonatan» = true ∧
     inPassage «rav-yehiel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 4 = ["ערסן", "יפה", "לחולה", "לרפואתו"]) ∧
    (arsanHeals c b = true ↔ (c = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.FeverOnceInThirtyDaysAndArsan
