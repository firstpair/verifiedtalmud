import VerifiedTalmud.Catalog
/-! 46a:8. Assume the proposed use as a lid. Adding vessel status as in the response distinguishes the lamp from loose stones. This models the specific answer to Rava’s objection about pebbles. It makes no general claim about every movable object. -/
namespace Talmud.LampCoverAndPebbles
open Catalog

def words : List String := ["רב", "אויא", "איקלע", "לבי", "רבא", "הוה", "מאיסן", "בי", "כרעיה", "בטינא", "אתיבי", "אפוריא", "קמיה", "דרבא", "איקפד", "רבא", "בעא", "לצעוריה", "א\"ל", "מ\"ט", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "שרגא", "דנפטא", "נמי", "שרי", "לטלטוליה", "א\"ל", "הואיל", "וחזיא", "לכסויי", "בה", "מנא", "אלא", "מעתה", "כל", "צרורות", "שבחצר", "מטלטלין", "הואיל", "וחזיא", "לכסויי", "בהו", "מנא", "א\"ל", "הא", "איכא", "תורת", "כלי", "עליה", "הני", "ליכא", "תורת", "כלי", "עליה", "מי", "לא", "תניא"]

def test (covers vessel : Bool) := covers && vessel

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 1 = ["יוסף"]) else
  false

theorem textualCase (lamp stone : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 31).take 5 = ["הואיל", "וחזיא", "לכסויי", "בה", "מנא"] ∧
     (words.drop 38).take 4 = ["כל", "צרורות", "שבחצר", "מטלטלין"]) ∧
    (test true lamp ≠ test true stone ↔ lamp ≠ stone) := by
  refine ⟨by decide, ?_⟩
  cases lamp <;> cases stone <;> decide

theorem consequence (cover vessel : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 48).take 5 = ["הא", "איכא", "תורת", "כלי", "עליה"] ∧
     (words.drop 53).take 5 = ["הני", "ליכא", "תורת", "כלי", "עליה"]) ∧
    (test cover vessel ≠ cover ↔ cover = true ∧ vessel = false) := by
  refine ⟨by decide, ?_⟩
  cases cover <;> cases vessel <;> decide

end Talmud.LampCoverAndPebbles
