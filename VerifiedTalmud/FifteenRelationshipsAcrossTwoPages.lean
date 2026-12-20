import VerifiedTalmud.Catalog
/-! 2a:2–3, 2a:4. Strip initial conjunctions. The man’s three descendants precede the wife’s three descendants and three relations in the ascending generations. Count descriptions without claiming that one person can occupy only one role. The four relations through the wife of a maternal brother bring the count to thirteen. The first line on the next side supplies two more. Check the list for repetitions of descriptions. -/
namespace Talmud.FifteenRelationshipsAcrossTwoPages
open Catalog

def paragraph2 : List String := ["ואלו", "הן", "בתו", "ובת", "בתו", "ובת", "בנו", "בת", "אשתו"]
def paragraph3 : List String := ["ובת", "בנה", "ובת", "בתה", "חמותו", "ואם", "חמותו", "ואם", "חמיו"]
def paragraph4 : List String := ["אחותו", "מאמו", "ואחות", "אמו", "ואחות", "אשתו", "ואשת", "אחיו", "מאמו"]
def context2ap1 : List String := ["מתני׳", "חמש", "עשרה", "נשים", "פוטרות", "צרותיהן", "וצרות", "צרותיהן", "מן", "החליצה", "ומן", "היבום", "עד", "סוף", "העולם"]
def context2bp1 : List String := ["ואשת", "אחיו", "שלא", "היה", "בעולמו", "וכלתו", "הרי", "אלו", "פוטרות", "צרותיהן", "וצרות", "צרותיהן", "מן", "החליצה", "ומן", "הייבום", "עד", "סוף", "העולם"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4

def firstNine := ["בתו", "בת בתו", "בת בנו", "בת אשתו", "בת בנה",
  "בת בתה", "חמותו", "אם חמותו", "אם חמיו"]
def nextFour := ["אחותו מאמו", "אחות אמו", "אחות אשתו", "אשת אחיו מאמו"]
def lastTwo := ["אשת אחיו שלא היה בעולמו", "כלתו"]
def relations := firstNine ++ nextFour ++ lastTwo

theorem theOpeningGroups :
    ((context2ap1.drop 1).take 3 = ["חמש", "עשרה", "נשים"] ∧
     (words.drop 2).take 7 = ["בתו", "ובת", "בתו", "ובת", "בנו", "בת", "אשתו"] ∧
     (words.drop 9).take 9 = ["ובת", "בנה", "ובת", "בתה", "חמותו", "ואם", "חמותו", "ואם", "חמיו"]) ∧
    (firstNine.take 3 = ["בתו","בת בתו","בת בנו"] ∧ (firstNine.drop 3).take 3 = ["בת אשתו","בת בנה","בת בתה"] ∧ (firstNine.drop 6).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem acrossTheFolio :
    ((context2ap1.drop 1).take 3 = ["חמש", "עשרה", "נשים"] ∧
     (context2bp1.drop 0).take 6 = ["ואשת", "אחיו", "שלא", "היה", "בעולמו", "וכלתו"] ∧
     (words.drop 18).take 9 = ["אחותו", "מאמו", "ואחות", "אמו", "ואחות", "אשתו", "ואשת", "אחיו", "מאמו"]) ∧
    ((firstNine ++ nextFour).length = 13 ∧ relations.length = 15 ∧ relations.Nodup ∧ relations.drop 13 = lastTwo) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifteenRelationshipsAcrossTwoPages
