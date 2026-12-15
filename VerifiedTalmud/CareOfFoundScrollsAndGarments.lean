import VerifiedTalmud.Catalog
/-! 29b:4–6. At the thirty-day interval compare the literate finder with the finder unable to read. Fragile marks the entire no-handling class. Compare maintenance alone with display for personal honor. -/
namespace Talmud.CareOfFoundScrollsAndGarments
open Catalog

def paragraph4 : List String := ["מתני׳", "מצא", "ספרים", "קורא", "בהן", "אחד", "לשלשים", "יום", "ואם", "אינו", "יודע", "לקרות", "גוללן", "אבל", "לא", "ילמוד", "בהן", "בתחלה", "ולא", "יקרא", "אחר", "עמו"]
def paragraph5 : List String := ["מצא", "כסות", "מנערה", "אחד", "לשלשים", "יום", "ושוטחה", "לצרכה", "אבל", "לא", "לכבודו"]
def paragraph6 : List String := ["כלי", "כסף", "וכלי", "נחושת", "משתמש", "בהן", "לצרכן", "אבל", "לא", "לשחקן", "כלי", "זהב", "וכלי", "זכוכית", "לא", "יגע", "בהן", "עד", "שיבא", "אליהו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev care (literate : Bool) := if literate then "קורא" else "גוללן"
abbrev preserve (needsCare personalUse fragile : Bool) := needsCare && !personalUse && !fragile

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 52).take 1 = ["אליהו"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 3).take 10 = ["קורא", "בהן", "אחד", "לשלשים", "יום", "ואם", "אינו", "יודע", "לקרות", "גוללן"]) ∧
    ((care l = "גוללן" ↔ l = false) ∧ care l ≠ care (!l)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 28).take 5 = ["ושוטחה", "לצרכה", "אבל", "לא", "לכבודו"] ∧
     (words.drop 43).take 10 = ["כלי", "זהב", "וכלי", "זכוכית", "לא", "יגע", "בהן", "עד", "שיבא", "אליהו"]) ∧
    (preserve true false f = !f ∧ preserve true true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CareOfFoundScrollsAndGarments
