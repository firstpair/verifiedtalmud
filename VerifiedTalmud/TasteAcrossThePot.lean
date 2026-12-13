import VerifiedTalmud.Catalog
/-! 100a:6. All three parts named in Rabba bar bar Ḥana’s teaching are present. Model the necessary taste condition alone. -/
namespace Talmud.TasteAcrossThePot
open Catalog

def words : List String := ["דרש", "רבה", "בר", "בר", "חנה", "חתיכה", "של", "נבלה", "ושל", "דג", "טמא", "אינה", "אוסרת", "עד", "שתתן", "טעם", "ברוטב", "ובקיפה", "ובחתיכות"]

def named (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false
def reachesAll (broth solids pieces : Bool) := broth && solids && pieces

theorem required (a b c : Bool) :
    named «rabbah-bar-bar-chanah» = true ∧
    (words.drop 11).take 8 = ["אינה", "אוסרת", "עד", "שתתן", "טעם", "ברוטב", "ובקיפה", "ובחתיכות"] ∧
    (reachesAll a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem onePart (p : Bool) :
    named «rabbah-bar-bar-chanah» = true ∧
    (words.drop 5).take 6 = ["חתיכה", "של", "נבלה", "ושל", "דג", "טמא"] ∧
    (words.drop 16).take 3 = ["ברוטב", "ובקיפה", "ובחתיכות"] ∧
    (reachesAll false false p = false) := by
  cases p <;> decide

end Talmud.TasteAcrossThePot
