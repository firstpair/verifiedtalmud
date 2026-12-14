import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9a:19–21. A true flag marks a lamb. The verse speaks of a lamb and of a goat, each in its own clause. The lamb clause includes the Paschal offering for the fat tail. The goat clause shows that a goat does not need it. -/
namespace Talmud.IfALambIfAGoat
open Catalog

def paragraph19 : List String := ["מתקיף", "לה", "רב", "חנא", "בגדתאה", "ומי", "מצית", "אמרת", "דכי", "כתיב", "האי", "במותר", "פסח", "כתיב", "והא", "מדכתיב", "(ויקרא", "ג,", "ז)", "אם", "כשב", "(ויקרא", "ג,", "יב)", "אם", "עז", "מכלל", "דלאו", "במותר", "פסח", "כתיב"]
def paragraph20 : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "כבש", "לרבות", "את", "הפסח", "לאליה"]
def paragraph21 : List String := ["כשהוא", "אומר", "אם", "כבש", "לרבות", "פסח", "שעיברה", "שנתה", "ושלמים", "הבאים", "מחמת", "פסח", "לכל", "מצות", "שלמים", "שיטענו", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק", "כשהוא", "אומר", "אם", "עז", "הפסיק", "הענין", "לימד", "על", "העז", "שאינה", "טעונה", "אליה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev needsFatTail (lamb : Bool) := lamb

def inPassage (p : Person) : Bool :=
  if p = «rav-hana-of-baghdad» then decide ((words.drop 3).take 2 = ["חנא", "בגדתאה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-hana-of-baghdad» = true ∧
     (words.drop 19).take 2 = ["אם", "כשב"] ∧
     (words.drop 24).take 2 = ["אם", "עז"] ∧
     (words.drop 26).take 5 = ["מכלל", "דלאו", "במותר", "פסח", "כתיב"]) ∧
    (needsFatTail a = needsFatTail b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-hana-of-baghdad» = true ∧
     (words.drop 35).take 5 = ["כבש", "לרבות", "את", "הפסח", "לאליה"] ∧
     (words.drop 67).take 6 = ["לימד", "על", "העז", "שאינה", "טעונה", "אליה"]) ∧
    (needsFatTail l = false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.IfALambIfAGoat
