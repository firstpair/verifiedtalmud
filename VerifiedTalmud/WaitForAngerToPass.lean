import VerifiedTalmud.Catalog
/-! 7a:5. The flag records a moment of anger. The answer to Moses contrasts the present moment with a later one. -/
namespace Talmud.WaitForAngerToPass
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "משום", "ר'", "יוסי", "מנין", "שאין", "מרצין", "לו", "לאדם", "בשעת", "כעסו", "דכתיב", "(שמות", "לג,", "יד)", "פני", "ילכו", "והנחותי", "לך", "אמר", "לו", "הקב\"ה", "למשה", "המתן", "לי", "עד", "שיעברו", "פנים", "של", "זעם", "ואניח", "לך"]

abbrev appeasable (angry : Bool) := !angry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["ר'", "יוסי"]) else
  if p = «moses» then decide ((words.drop 23).take 1 = ["למשה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «moses» = true ∧
     (words.drop 6).take 6 = ["שאין", "מרצין", "לו", "לאדם", "בשעת", "כעסו"]) ∧
    (appeasable a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «moses» = true ∧
     (words.drop 24).take 9 = ["המתן", "לי", "עד", "שיעברו", "פנים", "של", "זעם", "ואניח", "לך"]) ∧
    (appeasable a ≠ appeasable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WaitForAngerToPass
