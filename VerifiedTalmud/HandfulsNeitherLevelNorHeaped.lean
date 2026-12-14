import VerifiedTalmud.Catalog
/-! 48a:3. The flags mark a leveled and a heaped measure. The teaching rejects both. The answer is a third possibility between his two. -/
namespace Talmud.HandfulsNeitherLevelNorHeaped
open Catalog

def words : List String := ["בעי", "רב", "פפא", "מלא", "חפניו", "שאמרו", "מחוקות", "או", "גדושות", "א\"ל", "רבי", "אבא", "לרב", "אשי", "ת\"ש", "מלא", "חפניו", "שאמרו", "לא", "מחוקות", "ולא", "גדושות", "אלא", "טפופות"]

abbrev valid (leveled heaped : Bool) := !leveled && !heaped

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 6 = ["לא", "מחוקות", "ולא", "גדושות", "אלא", "טפופות"]) ∧
    (valid a b = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 6 = ["מלא", "חפניו", "שאמרו", "מחוקות", "או", "גדושות"]) ∧
    (valid true b = false ∧ valid a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HandfulsNeitherLevelNorHeaped
