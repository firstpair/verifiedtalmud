import VerifiedTalmud.Catalog
/-! 58b:5–6. The baraita reads that sustenance was instituted in exchange for her handiwork (the Gemara reverses it); the first flag marks that the husband sustains her, the second the enactment. Without sustenance he does not receive her handiwork. She works and eats; the Gemara limits this to a wife he does not sustain. The first flag marks consecration, the second that he sustains her. -/
namespace Talmud.SustenanceForHandiwork
open Catalog

def paragraph5 : List String := ["מיתיבי", "תקנו", "מזונות", "תחת", "מעשה", "ידיה", "אימא", "תקנו", "מעשה", "ידיה", "תחת", "מזונות"]
def paragraph6 : List String := ["לימא", "מסייע", "ליה", "המקדיש", "מעשה", "ידי", "אשתו", "הרי", "היא", "עושה", "ואוכלת", "מאי", "לאו", "בניזונת", "לא", "בשאינה", "ניזונת"]

def words : List String := paragraph5 ++ paragraph6
abbrev husbandGets (sustains instituted : Bool) : Bool := sustains && instituted
abbrev sheEats (consecrated sustained : Bool) : Bool := consecrated && !sustained

theorem textualCase (i : Bool) :
    ((words.drop 1).take 5 = ["תקנו", "מזונות", "תחת", "מעשה", "ידיה"]) ∧
    (husbandGets false i = false ∧ husbandGets true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    ((words.drop 19).take 4 = ["הרי", "היא", "עושה", "ואוכלת"]) ∧
    (sheEats true false = true ∧ sheEats c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SustenanceForHandiwork
