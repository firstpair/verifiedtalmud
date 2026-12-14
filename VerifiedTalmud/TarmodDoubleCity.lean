import VerifiedTalmud.Catalog
/-! 17a:4–5. The flag records the declaration made about the exiled group. The two flags mark destruction on each side. The explanation is that settlement moves to the other side. -/
namespace Talmud.TarmodDoubleCity
open Catalog

def paragraph4 : List String := ["איכא", "דאמרי", "כי", "אמריתה", "קמיה", "דשמואל", "א\"ל", "לא", "זזו", "משם", "עד", "שעשאום", "עובדי", "כוכבים", "גמורים", "שנאמר", "(הושע", "ה,", "ז)", "בה'", "בגדו", "כי", "בנים", "זרים", "ילדו"]
def paragraph5 : List String := ["יתיב", "רב", "יוסף", "אחוריה", "דרב", "כהנא", "ויתיב", "רב", "כהנא", "קמיה", "דרב", "יהודה", "ויתיב", "וקאמר", "עתידין", "ישראל", "דעבדי", "יומא", "טבא", "כי", "חרבי", "תרמוד", "והא", "חריב", "ההיא", "תמוד", "הואי", "רב", "אשי", "אמר", "היינו", "תרמוד", "היינו", "תמוד", "אכפולי", "הוא", "דמכפל", "חריב", "מהאי", "גיסא", "אותיב", "מהאי", "גיסא", "ואי", "חריב", "מהאי", "גיסא", "אותיב", "מהאי", "גיסא"]

def words : List String := paragraph4 ++ paragraph5
abbrev fullGentiles (declared : Bool) := declared
abbrev standing (destroyedHere destroyedThere : Bool) := !(destroyedHere && destroyedThere)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["דשמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 27).take 1 = ["יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 35).take 2 = ["דרב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 53).take 1 = ["אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 8 = ["לא", "זזו", "משם", "עד", "שעשאום", "עובדי", "כוכבים", "גמורים"]) ∧
    (fullGentiles d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 62).take 6 = ["חריב", "מהאי", "גיסא", "אותיב", "מהאי", "גיסא"]) ∧
    (standing a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TarmodDoubleCity
