import VerifiedTalmud.Catalog
/-! 13a:9–10. The first flag marks a gentile’s share in the mother or the fetus, the second a priestly owner. Any gentile share exempts it: “in Israel”, not in others. Mitzvot: 0 firstborn of a kosher animal, 1 redemption of the son, 2 firstborn of a donkey. Priests and Levites are exempt only from the last two. -/
namespace Talmud.FetusOfAGentilesCowAndThePriests
open Catalog

def paragraph9 : List String := ["מתני׳", "הלוקח", "עובר", "פרתו", "של", "עובד", "כוכבים", "והמוכר", "לו", "אע\"פ", "שאינו", "רשאי", "והמשתתף", "לו", "והמקבל", "ממנו", "והנותן", "לו", "בקבלה", "פטור", "מן", "הבכורה", "שנאמר", "בישראל", "אבל", "לא", "באחרים"]
def paragraph10 : List String := ["הכהנים", "והלוים", "חייבים", "שלא", "נפטרו", "מבכור", "בהמה", "טהורה", "אלא", "מפדיון", "הבן", "ומפטר", "חמור:"]

def words : List String := paragraph9 ++ paragraph10
abbrev holyFirstborn (gentileShare priestOwner : Bool) : Bool := !gentileShare
abbrev exempt (priest : Bool) (mitzva : Nat) : Bool := priest && mitzva != 0

theorem textualCase (p : Bool) :
    ((words.drop 1).take 6 = ["הלוקח", "עובר", "פרתו", "של", "עובד", "כוכבים"]) ∧
    (holyFirstborn true p = false ∧ holyFirstborn false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 30).take 10 = ["שלא", "נפטרו", "מבכור", "בהמה", "טהורה", "אלא", "מפדיון", "הבן", "ומפטר", "חמור:"]) ∧
    (exempt true 0 = false ∧ exempt true 1 = true ∧ exempt true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusOfAGentilesCowAndThePriests
