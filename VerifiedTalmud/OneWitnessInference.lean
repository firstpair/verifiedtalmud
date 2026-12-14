import VerifiedTalmud.Catalog
/-! 3b:18–19. The flag records that the later testimony, which forbids her permanently, stands on one witness. The argument is stated in order to be refuted by the verses. Carry the number from the verse about testimony over to this case, as the analogy does. -/
namespace Talmud.OneWitnessInference
open Catalog

def paragraph18 : List String := ["וק\"ו", "לעדות", "הראשונה", "מעתה", "ומה", "עדות", "האחרונה", "שאוסרתה", "איסור", "עולם", "מתקיימת", "בעד", "אחד", "עדות", "הראשונה", "שאין", "אוסרתה", "איסור", "עולם", "אינו", "דין", "שתתקיים", "בעד", "אחד"]
def paragraph19 : List String := ["ת\"ל", "(דברים", "כד,", "א)", "כי", "מצא", "בה", "ערות", "דבר", "ולהלן", "הוא", "אומר", "(דברים", "יט,", "טו)", "על", "פי", "שני", "עדים", "או", "על", "פי", "שלשה", "עדים", "יקום", "דבר", "מה", "דבר", "האמור", "להלן", "על", "פי", "שנים", "עדים", "אף", "כאן", "על", "פי", "שנים"]

def words : List String := paragraph18 ++ paragraph19
abbrev earlierByOne (laterByOne : Bool) := laterByOne

theorem textualCase (l : Bool) :
    ((words.drop 19).take 5 = ["אינו", "דין", "שתתקיים", "בעד", "אחד"]) ∧
    (earlierByOne l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (there here : Nat) :
    ((words.drop 50).take 13 = ["מה", "דבר", "האמור", "להלן", "על", "פי", "שנים", "עדים", "אף", "כאן", "על", "פי", "שנים"]) ∧
    (there = 2 → here = there → 1 < here) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneWitnessInference
