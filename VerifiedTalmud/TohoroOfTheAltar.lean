import VerifiedTalmud.Catalog
/-! 59a:9–10. Code 1 is the midpoint of the altar, code 2 its exposed surface. At first he read “half the altar”, as noon is half the day. Since the blood is sprinkled after raking the coals aside, he read tohoro as the exposed surface of the altar. -/
namespace Talmud.TohoroOfTheAltar
open Catalog

def paragraph9 : List String := ["הזה", "ממנו", "על", "טהרו", "של", "מזבח", "מאי", "טהרו", "אמר", "רבה", "בר", "רב", "שילא", "פלגיה", "דמזבח", "כדאמרי", "אינשי", "טהר", "טיהרא", "והוי", "פלגיה", "דיומא"]
def paragraph10 : List String := ["מיתיבי", "כשהוא", "מזה", "אינו", "מזה", "לא", "ע\"ג", "האפר", "ולא", "ע\"ג", "הגחלים", "אלא", "חותה", "גחלים", "אילך", "ואילך", "ומזה", "אלא", "אמר", "רבה", "בר", "רב", "שילא", "על", "גלויה", "דמזבח", "כדכתיב", "(שמות", "כד,", "י)", "וכעצם", "השמים", "לטוהר"]

def words : List String := paragraph9 ++ paragraph10
abbrev tohoro (exposedReading : Bool) (firstReading : Bool) : Nat := if exposedReading then 2 else if firstReading then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 9).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  false

theorem textualCase  :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 13).take 2 = ["פלגיה", "דמזבח"]) ∧
    (tohoro false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 45).take 3 = ["על", "גלויה", "דמזבח"]) ∧
    (tohoro true f = 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TohoroOfTheAltar
