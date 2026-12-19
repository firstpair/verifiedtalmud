import VerifiedTalmud.Catalog
/-! 49b:1–3. Hard. Asked. -/
namespace Talmud.HardestTempleService
open Catalog

def paragraph1 : List String := ["כיצד", "הוא", "עושה", "אוחז", "את", "הבזך", "בראש", "אצבעותיו", "ויש", "אומרים", "בשיניו", "ומעלה", "בגודלו", "עד", "שמגעת", "לבין", "אצילי", "ידיו", "וחוזר", "ומחזירה", "לתוך", "חפניו", "וצוברה", "כדי", "שיהא", "עשנה", "שוהה", "לבוא", "ויש", "אומרים", "מפזרה", "כדי", "שיהא", "עשנה", "ממהרת", "לבוא"]
def paragraph2 : List String := ["וזו", "היא", "עבודה", "קשה", "שבמקדש", "זו", "היא", "ותו", "לא", "והא", "איכא", "מליקה", "והא", "איכא", "קמיצה", "אלא", "זו", "היא", "עבודה", "קשה", "מעבודות", "קשות", "שבמקדש", "שמע", "מינה", "חופן", "וחוזר", "וחופן", "שמע", "מינה"]
def paragraph3 : List String := ["איבעיא", "להו", "שחט", "ומת", "מה", "הוא", "שיכנס", "אחר", "בדמו", "מי", "אמרינן", "בפר", "ואפילו", "בדמו", "של", "פר", "או", "דילמא", "בפר", "ולא", "בדמו", "של", "פר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev hard5250 : Bool := true

theorem textualCase  :
    ((words.drop 36).take 5 = ["וזו", "היא", "עבודה", "קשה", "שבמקדש"]) ∧
    (hard5250 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 68).take 7 = ["שחט", "ומת", "מה", "הוא", "שיכנס", "אחר", "בדמו"]) ∧
    (hard5250 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HardestTempleService
