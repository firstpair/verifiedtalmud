import VerifiedTalmud.Catalog
/-! 54a:4–5. Trivially, the advice applies when one has the means, as Rav’s words to his student put it. The flag records having the means. -/
namespace Talmud.SeizeAndEat
open Catalog

def paragraph4 : List String := ["א\"ל", "שמואל", "לרב", "יהודה", "שיננא", "חטוף", "ואכול", "חטוף", "ואישתי", "דעלמא", "דאזלינן", "מיניה", "כהלולא", "דמי"]
def paragraph5 : List String := ["א\"ל", "רב", "לרב", "המנונא", "בני", "אם", "יש", "לך", "היטב", "לך", "שאין", "בשאול", "תענוג", "ואין", "למות", "התמהמה", "ואם", "תאמר", "אניח", "לבני", "חוק", "בשאול", "מי", "יגיד", "לך", "בני", "האדם", "דומים", "לעשבי", "השדה", "הללו", "נוצצין", "והללו", "נובלין"]

def words : List String := paragraph4 ++ paragraph5
abbrev enjoyNow (hasMeans : Bool) := hasMeans

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 15).take 1 = ["רב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["חטוף", "ואכול", "חטוף", "ואישתי"]) ∧
    (enjoyNow true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["אם", "יש", "לך", "היטב", "לך"]) ∧
    (enjoyNow m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SeizeAndEat
