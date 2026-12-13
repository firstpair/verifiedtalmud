import VerifiedTalmud.Catalog
/-! 37b:8. An animal has been placed on its feet. Test whether the further evidence about chewing changes the reported criterion. -/
namespace Talmud.StandingWithoutSupport
open Catalog

def words : List String := ["ה\"ד", "מסוכנת", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "שמעמידין", "אותה", "ואינה", "עומדת", "רב", "חנינא", "בר", "שלמיא", "משמיה", "דרב", "אמר", "אפילו", "אוכלת", "בקעיות", "רמי", "בר", "יחזקאל", "אמר", "אפילו", "אוכלת", "קורות"]

def named (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "כל"]) else
  false
def danger (stands _woodEaten : Bool) := !stands

theorem chewing (s : Bool) :
    named «rav-yehudah-b-yechezkel» = true ∧
    named «rav» = true ∧
    (words.drop 19).take 3 = ["אפילו", "אוכלת", "בקעיות"] ∧
    (words.drop 26).take 3 = ["אפילו", "אוכלת", "קורות"] ∧
    (danger s true = danger s false) := by
  cases s <;> decide

theorem standing (w : Bool) :
    named «rav-yehudah-b-yechezkel» = true ∧
    named «rav» = true ∧
    (words.drop 7).take 5 = ["כל", "שמעמידין", "אותה", "ואינה", "עומדת"] ∧
    (danger false w = true ∧ danger true w = false) := by
  cases w <;> decide

end Talmud.StandingWithoutSupport
