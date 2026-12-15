import VerifiedTalmud.Catalog
/-! 80b:6–8. The flags mark Abaye’s view and atonement with the middle animal. In the first view the other two die only when he atoned with the middle; Abaye says both die whichever one he used, as each replaces the others. The flag marks a thanks offering mixed with its substitute after one died. The survivor has no remedy, since loaves may or may not be required. -/
namespace Talmud.ReplacementsAllDie
open Catalog

def paragraph6 : List String := ["נתכפר", "בשלישית", "שניה", "תמות", "וראשונה", "תרעה", "נתכפר", "באמצעית", "שתיהן", "ימותו", "אביי", "אמר", "אפילו", "נתכפר", "באחת", "מהן", "שתיהן", "ימותו", "כולהו", "חליפין", "דהדדי", "נינהו"]
def paragraph7 : List String := ["מאי", "וכן", "מהו", "דתימא", "התם", "הוא", "דאיכא", "למימר", "מרבה", "בתודות", "הוא", "אבל", "הכא", "דליכא", "למימר", "מרבה", "בחטאות", "הוא", "אימא", "לא", "קמ\"ל"]
def paragraph8 : List String := ["תני", "רבי", "חייא", "תודה", "שנתערבה", "בתמורתה", "ומתה", "אחת", "מהן", "חבירתה", "אין", "לה", "תקנה", "היכי", "נעביד", "נקריב", "לחם", "בהדה", "דלמא", "תמורה", "היא", "לא", "נקריב", "לחם", "בהדה", "דלמא", "תודה", "היא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev dies (abaye atonedWithMiddle : Bool) : Bool := abaye || atonedWithMiddle
abbrev hasRemedy (mixedAndOneDied : Bool) : Bool := !mixedAndOneDied

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 45).take 1 = ["חייא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 8 = ["אביי", "אמר", "אפילו", "נתכפר", "באחת", "מהן", "שתיהן", "ימותו"]) ∧
    (dies true m = true ∧ dies false true = true ∧ dies false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 52).take 4 = ["חבירתה", "אין", "לה", "תקנה"]) ∧
    (hasRemedy true = false ∧ hasRemedy false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReplacementsAllDie
