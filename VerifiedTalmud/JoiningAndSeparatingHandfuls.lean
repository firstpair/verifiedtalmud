import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:5–6. Menachot 23b names Rav Kahana and the sons of Ḥiyya. The aligned translation identifies the questioner and respondents. The sons report a related rule without deciding the level of joining. Vary that level while holding the analogous result fixed. Each offering needs a handful from its own material. One successful separation cannot by itself satisfy the test. -/
namespace Talmud.JoiningAndSeparatingHandfuls
open Catalog

def paragraph5 : List String := ["הדר", "איהו", "בעא", "מינייהו", "מהו", "לקמוץ", "מזה", "על", "זה", "צירוף", "דאורייתא", "או", "דרבנן"]
def paragraph6 : List String := ["אמרו", "לו", "זו", "לא", "שמענו", "כיוצא", "בו", "שמענו", "דתנן", "שני", "מנחות", "שלא", "נקמצו", "ונתערבו", "זו", "בזו", "אם", "יכול", "לקמוץ", "מזו", "בפני", "עצמה", "ומזו", "בפני", "עצמה", "כשירות", "ואם", "לאו", "פסולות"]

def words : List String := paragraph5 ++ paragraph6
abbrev cross1256 (torahLevel : Bool) := torahLevel
abbrev separate1256 (first second : Bool) := first && second
abbrev answers1256 (level a b : Bool) := (cross1256 level,separate1256 a b)

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 0).take 4 = ["הדר", "איהו", "בעא", "מינייהו"]) else
  if p = «sons-of-hiyya-menachot» then decide ((words.drop 13).take 2 = ["אמרו", "לו"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «sons-of-hiyya-menachot» = true ∧
     (words.drop 4).take 9 = ["מהו", "לקמוץ", "מזה", "על", "זה", "צירוף", "דאורייתא", "או", "דרבנן"] ∧
     (words.drop 15).take 6 = ["זו", "לא", "שמענו", "כיוצא", "בו", "שמענו"]) ∧
    ((answers1256 true a b).1 ≠ (answers1256 false a b).1 ∧ (answers1256 true a b).2 = (answers1256 false a b).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «sons-of-hiyya-menachot» = true ∧
     (words.drop 29).take 13 = ["אם", "יכול", "לקמוץ", "מזו", "בפני", "עצמה", "ומזו", "בפני", "עצמה", "כשירות", "ואם", "לאו", "פסולות"]) ∧
    (separate1256 a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JoiningAndSeparatingHandfuls
