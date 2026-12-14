import VerifiedTalmud.Catalog
/-! 60a:5–7. It is a bill of divorce and not a bill of divorce; if he dies she performs ḥalitza and not levirate marriage. The first flag marks the doubtful divorce. Rav Ḥanina, who raises the objection, has no plain catalog entry. On his view a bill that leaves a remainder is nothing, so she should be able to do levirate marriage; the flags mark the remainder and that she is still married. -/
namespace Talmud.FromTodayAndAfterDeathForTheYavam
open Catalog

def paragraph5 : List String := ["מתיב", "רב", "חנינא", "מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט", "ואם", "מת", "חולצת", "ולא", "מתייבמת"]
def paragraph6 : List String := ["בשלמא", "לרב", "מסייעא", "ליה", "לשמואל", "נמי", "הא", "מני", "רבנן", "היא", "ואנן", "דאמרי", "כרבי"]
def paragraph7 : List String := ["אלא", "לר'", "יוחנן", "דאמר", "שיורא", "הוי", "כל", "גיטא", "דמשייר", "בה", "ולא", "כלום", "הוא", "יבומי", "מייבם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mustDoChalitza (divorceDoubtful marriedNow : Bool) := divorceDoubtful && marriedNow
abbrev mayDoYibum (leavesRemainder : Bool) (stillMarried : Bool) := leavesRemainder && stillMarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 3 = ["לר'", "יוחנן", "דאמר"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["לרב", "מסייעא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 2 = ["לשמואל", "נמי"]) else
  if p = «rabi» then decide ((words.drop 25).take 2 = ["דאמרי", "כרבי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 8 = ["גט", "ואינו", "גט", "ואם", "מת", "חולצת", "ולא", "מתייבמת"]) ∧
    (mustDoChalitza true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 33).take 9 = ["כל", "גיטא", "דמשייר", "בה", "ולא", "כלום", "הוא", "יבומי", "מייבם"]) ∧
    (mayDoYibum true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FromTodayAndAfterDeathForTheYavam
