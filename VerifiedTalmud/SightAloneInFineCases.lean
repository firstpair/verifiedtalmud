import VerifiedTalmud.Catalog
/-! 34a:20–21. Flags: a capital case, the witness saw, the witness knows the facts. One must know whether the victim was a gentile or a Jew, whole or terefa, so sight alone is not enough. Rabbi Aḥa is not named: the catalog’s entry for that spelling is the Amora Rav Aḥa, and here he is a Tanna. Fines, like capital cases, require knowledge (was she a gentile, a virgin), so they are treated like capital cases and sight alone does not count. -/
namespace Talmud.SightAloneInFineCases
open Catalog

def paragraph20 : List String := ["אפי'", "תימא", "אית", "ליה", "דרבי", "אחא", "בשלמא", "ידיעה", "בלא", "ראיה", "משכחת", "לה", "אלא", "ראיה", "בלא", "ידיעה", "היכי", "משכחת", "לה", "מי", "לא", "בעי", "מידע", "אם", "עובד", "כוכבים", "הרג", "או", "ישראל", "הרג", "אם", "אדם", "טרפה", "הרג", "או", "שלם", "הרג"]
def paragraph21 : List String := ["ש\"מ", "קסבר", "רבי", "יוסי", "הגלילי", "משביע", "עדי", "קנס", "פטור", "דאי", "ס\"ד", "חייב", "נהי", "דידיעה", "בלא", "ראיה", "אשכחן", "לה", "ראיה", "בלא", "ידיעה", "מי", "לא", "בעי", "מידע", "נכרית", "בעל", "בת", "ישראל", "בעל", "בתולה", "בעל", "בעולה", "בעל"]

def words : List String := paragraph20 ++ paragraph21
abbrev admissible (capital sight knowledge : Bool) : Bool := if capital then knowledge else sight || knowledge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 39).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 12).take 7 = ["אלא", "ראיה", "בלא", "ידיעה", "היכי", "משכחת", "לה"]) ∧
    (admissible true true false = false ∧ admissible true false true = true ∧ admissible false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 42).take 4 = ["משביע", "עדי", "קנס", "פטור"]) ∧
    (admissible true a b = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SightAloneInFineCases
