import VerifiedTalmud.Catalog
/-! 71a:13. In the stated restrictions on transmitting the forty-two-letter name, the last three disqualifiers remain independent even with all positive qualifications. Treat the six conditions as necessary tests only. With all three disqualifiers absent, failure of any positive requirement defeats the test. -/
namespace Talmud.FortyTwoRecipientConditions
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "שם", "בן", "ארבעים", "ושתים", "אותיות", "אין", "מוסרין", "אותו", "אלא", "למי", "שצנוע", "ועניו", "ועומד", "בחצי", "ימיו", "ואינו", "כועס", "ואינו", "משתכר", "ואינו", "מעמיד", "על", "מדותיו", "וכל", "היודעו", "והזהיר", "בו", "והמשמרו", "בטהרה", "אהוב", "למעלה", "ונחמד", "למטה", "ואימתו", "מוטלת", "על", "הבריות", "ונוחל", "שני", "עולמים", "העולם", "הזה", "והעולם", "הבא"]

def meets (modest humble mature angry drunk exacting : Bool) := modest && humble && mature && !angry && !drunk && !exacting

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "שם"]) else
  false

theorem textualCase (a d e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 5 = ["שצנוע", "ועניו", "ועומד", "בחצי", "ימיו"] ∧
     (words.drop 20).take 8 = ["ואינו", "כועס", "ואינו", "משתכר", "ואינו", "מעמיד", "על", "מדותיו"]) ∧
    (meets true true true a d e = false ↔ a = true ∨ d = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> cases e <;> decide

theorem consequence (m h k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["אין", "מוסרין", "אותו", "אלא", "למי"] ∧
     (words.drop 15).take 5 = ["שצנוע", "ועניו", "ועומד", "בחצי", "ימיו"]) ∧
    (meets m h k false false false = false ↔ m = false ∨ h = false ∨ k = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> cases k <;> decide

end Talmud.FortyTwoRecipientConditions
