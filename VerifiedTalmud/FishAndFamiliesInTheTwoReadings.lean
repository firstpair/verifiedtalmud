import VerifiedTalmud.Catalog
/-! 75a:8–9. Fish selects the literal reading. False selects the reading about newly forbidden relationships. Consider only the objection from families and the answer that both complaints occurred. -/
namespace Talmud.FishAndFamiliesInTheTwoReadings
open Catalog

def paragraph8 : List String := ["בשלמא", "למאן", "דאמר", "דגים", "אבל", "עריות", "לא", "פריצי", "בהו", "היינו", "דכתב", "(שיר", "השירים", "ד,", "יב)", "גן", "נעול", "אחותי", "כלה", "[גו']", "אלא", "למ\"ד", "עריות", "מאי", "מעין", "חתום", "מהנך", "דאסירין", "לא", "פריצי", "בהו"]
def paragraph9 : List String := ["בשלמא", "למאן", "דאמר", "עריות", "היינו", "דכתיב", "(במדבר", "יא,", "י)", "וישמע", "משה", "את", "העם", "בוכה", "למשפחותיו", "על", "עסקי", "משפחותיו", "שנאסרו", "להם", "לשכב", "אצלם", "אלא", "למאן", "דאמר", "דגים", "מאי", "בוכה", "למשפחותיו", "הא", "והא", "הואי"]

def words : List String := paragraph8 ++ paragraph9
abbrev heardBy := «moses»
abbrev explainsFamily (fish both : Bool) := !fish || both

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 41).take 1 = ["משה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 40).take 6 = ["וישמע", "משה", "את", "העם", "בוכה", "למשפחותיו"] ∧
     (words.drop 46).take 3 = ["על", "עסקי", "משפחותיו"]) ∧
    (heardBy = «moses» ∧ (explainsFamily f false = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 53).take 10 = ["אלא", "למאן", "דאמר", "דגים", "מאי", "בוכה", "למשפחותיו", "הא", "והא", "הואי"]) ∧
    (explainsFamily f true ≠ explainsFamily f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FishAndFamiliesInTheTwoReadings
