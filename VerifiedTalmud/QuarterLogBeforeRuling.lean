import VerifiedTalmud.Catalog
/-! 64a:7–8. The flag records having drunk a quarter log of wine. He says his mind is clear only after such a drink. Rava objects to dismissing the teaching and Rav Naḥman retracts. -/
namespace Talmud.QuarterLogBeforeRuling
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "שתה", "רביעית", "יין", "אל", "יורה", "אמר", "רב", "נחמן", "לא", "מעליא", "הא", "שמעתא", "דהא", "אנא", "כל", "כמה", "דלא", "שתינא", "רביעתא", "דחמרא", "לא", "צילא", "דעתאי"]
def paragraph8 : List String := ["אמר", "ליה", "רבא", "מאי", "טעמא", "אמר", "מר", "הכי", "האמר", "ר'", "אחא", "בר", "חנינא", "מאי", "דכתיב", "(משלי", "כט,", "ג)", "ורועה", "זונות", "יאבד", "הון", "כל", "האומר", "שמועה", "זו", "נאה", "וזו", "אינה", "נאה", "מאבד", "הונה", "של", "תורה", "אמר", "ליה", "הדרי", "בי"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayRule (drank : Bool) := !drank
abbrev nahmanClear (drank : Bool) := drank

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 1 = ["נחמן"]) else
  if p = «rava» then decide ((words.drop 30).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["שתה", "רביעית", "יין", "אל", "יורה"]) ∧
    (mayRule d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 64).take 2 = ["הדרי", "בי"]) ∧
    (mayRule d ≠ nahmanClear d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.QuarterLogBeforeRuling
