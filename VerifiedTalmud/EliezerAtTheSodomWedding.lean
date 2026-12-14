import VerifiedTalmud.Catalog
/-! 109b:8–9. The flag marks a man named as the one who invited the stranger. By the stipulation his cloak is taken, so each man Eliezer named fled, and Eliezer, Abraham’s servant, ate the meal. Code 1 marks the reading of rabba, great, as riva, the young woman: the outcry of Sodom was over the girl killed for feeding the poor. -/
namespace Talmud.EliezerAtTheSodomWedding
open Catalog

def paragraph8 : List String := ["הכי", "אתני", "בינייהו", "כל", "מאן", "דמזמין", "גברא", "לבי", "הילולא", "לשלח", "גלימא", "הוי", "האי", "הילולא", "אקלע", "אליעזר", "להתם", "ולא", "יהבו", "ליה", "נהמא", "כי", "בעי", "למסעד", "אתא", "אליעזר", "ויתיב", "לסיפא", "דכולהו", "אמרו", "ליה", "מאן", "אזמנך", "להכא", "א\"ל", "לההוא", "[דיתיב]", "אתה", "זמנתן", "[אמר", "דילמא", "שמעי", "בי", "דאנא", "אזמינתיה", "ומשלחי", "ליה", "מאניה", "דהאי", "גברא]", "שקל", "גלימיה", "ההוא", "דיתיב", "גביה", "ורהט", "לברא", "וכן", "עבד", "לכולהו", "עד", "דנפקי", "כולהו", "ואכלא", "איהו", "לסעודתא"]
def paragraph9 : List String := ["הויא", "ההיא", "רביתא", "דהות", "קא", "מפקא", "ריפתא", "לעניא", "בחצבא", "איגלאי", "מלתא", "שפיוה", "דובשא", "ואוקמוה", "על", "איגר", "שורא", "אתא", "זיבורי", "ואכלוה", "והיינו", "דכתיב", "(בראשית", "יח,", "כ)", "ויאמר", "ה'", "זעקת", "סדום", "ועמורה", "כי", "רבה", "ואמר", "רב", "יהודה", "אמר", "רב", "על", "עיסקי", "ריבה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev keepsCloak (namedAsInviter : Bool) : Bool := !namedAsInviter
abbrev outcryOver (p : Person) : Nat := if p = «rav» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «eliezer» then decide ((words.drop 15).take 1 = ["אליעזר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 99).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 101).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «eliezer» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 8 = ["כל", "מאן", "דמזמין", "גברא", "לבי", "הילולא", "לשלח", "גלימא"]) ∧
    (keepsCloak n = !n ∧ keepsCloak true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «eliezer» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 98).take 7 = ["ואמר", "רב", "יהודה", "אמר", "רב", "על", "עיסקי"]) ∧
    (outcryOver «rav» = 1 ∧ outcryOver «rav-yehudah-b-yechezkel» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerAtTheSodomWedding
