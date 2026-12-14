import VerifiedTalmud.Catalog
/-! 7a:16–18. So that the fetus dies first and she is not disgraced. The first flag marks execution, the second the blow to the womb; in a natural death the Gemara presumes the fetus dies first. The flags mark a baby born alive and a mother who died before him. A fetus dies first and does not inherit from his mother in the grave, as Rav Sheshet explains. -/
namespace Talmud.FetusOfAnExecutedWoman
open Catalog

def paragraph16 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "האשה", "היוצאה", "ליהרג", "מכין", "אותה", "כנגד", "בית", "הריון", "כדי", "שימות", "הוולד", "תחילה", "כדי", "שלא", "תבא", "לידי", "ניוול", "למימרא", "דהיא", "קדמה", "ומתה", "ברישא", "והא", "קיימא", "לן", "דוולד", "מיית", "ברישא"]
def paragraph17 : List String := ["דתנן", "תינוק", "בן", "יומו", "נוחל", "ומנחיל", "ואמר", "רב", "ששת", "נוחל", "בנכסי", "האם", "להנחיל", "לאחין", "מן", "האב"]
def paragraph18 : List String := ["דווקא", "בן", "יום", "אחד", "אבל", "עובר", "לא", "דהוא", "מיית", "ברישא", "ואין", "הבן", "יורש", "את", "אמו", "בקבר", "להנחיל", "לאחין", "מן", "האב"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev fetusDiesFirst (executed struckWomb : Bool) := !executed || struckWomb
abbrev passesToBrothers (bornAlive motherDiedFirst : Bool) := bornAlive && motherDiedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-sheshet» then decide ((words.drop 40).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 9 = ["מכין", "אותה", "כנגד", "בית", "הריון", "כדי", "שימות", "הוולד", "תחילה"]) ∧
    (fetusDiesFirst true true = true ∧ fetusDiesFirst true false = false ∧ fetusDiesFirst false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 49).take 7 = ["דווקא", "בן", "יום", "אחד", "אבל", "עובר", "לא"]) ∧
    (passesToBrothers true true = true ∧ passesToBrothers false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FetusOfAnExecutedWoman
