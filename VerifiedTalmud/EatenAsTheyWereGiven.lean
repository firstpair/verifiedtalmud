import VerifiedTalmud.Catalog
/-! 47a:7–9. The flags mark that she ate them as they were given, that the last was worth a peruta, and that any of them was. If she ate them, only the last counts. The flags mark Rabbi’s view and that “and” was said between the items. On Rabbi’s view each is a particular even without “and”. -/
namespace Talmud.EatenAsTheyWereGiven
open Catalog

def paragraph7 : List String := ["הניחא", "למאן", "דאמר", "אסיפא", "קאי", "ומאי", "עד", "שיהא", "באחת", "מהן", "שוה", "פרוטה", "עד", "שיהא", "באחרונה", "שוה", "פרוטה", "הכי", "נמי", "עד", "שיהא", "באחרונה", "שוה", "פרוטה"]
def paragraph8 : List String := ["אלא", "לרב", "ושמואל", "דאמרי", "תרוייהו", "ארישא", "קאי", "ואוכלת", "איצטריכא", "ליה", "הכא", "כללי", "קחשיב", "פרטי", "לא", "קא", "חשיב"]
def paragraph9 : List String := ["הא", "מני", "רבי", "היא", "דאמר", "לא", "שנא", "כזית", "כזית", "ולא", "שנא", "כזית", "וכזית", "פרטא", "הוי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev counts (ate lastWorth anyWorth : Bool) : Bool := if ate then lastWorth else anyWorth
abbrev particular (rabiView saidAnd : Bool) : Bool := rabiView || saidAnd

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 24).take 3 = ["אלא", "לרב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 3 = ["ושמואל", "דאמרי", "תרוייהו"]) else
  if p = «rabi» then decide ((words.drop 41).take 4 = ["הא", "מני", "רבי", "היא"]) else
  false

theorem textualCase (l a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 5 = ["עד", "שיהא", "באחרונה", "שוה", "פרוטה"]) ∧
    (counts true l a = l ∧ counts false l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 50).take 6 = ["ולא", "שנא", "כזית", "וכזית", "פרטא", "הוי"]) ∧
    (particular true a = true ∧ particular false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EatenAsTheyWereGiven
