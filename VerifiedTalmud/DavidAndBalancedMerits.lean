import VerifiedTalmud.Catalog
/-! 17a:8. In the balanced case cited in connection with David, absence of the specified exceptional offense is exactly what permits this appeal to mercy. If faults outnumber merits, the tie rule invoked in the reply does not apply. Even removing one fault reaches the required balance only from a lead of one. -/
namespace Talmud.DavidAndBalancedMerits
open Catalog

def words : List String := ["פושעי", "ישראל", "בגופן", "והא", "אמרת", "לית", "להו", "תקנתא", "כי", "לית", "להו", "תקנה", "ברוב", "עונות", "הכא", "מחצה", "עונות", "ומחצה", "זכיות", "ואית", "בהו", "נמי", "עון", "דפושעי", "ישראל", "בגופן", "לא", "סגיא", "ליה", "דלאו", "והבאתי", "את", "השלישית", "באש", "ואם", "לאו", "ורב", "חסד", "מטה", "כלפי", "חסד", "ועליהן", "אמר", "דוד", "אהבתי", "כי", "ישמע", "ה'"]

def tilt (faults merits : Nat) (exceptional : Bool) := faults = merits ∧ exceptional = false

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 43).take 1 = ["דוד"]) else
  false

theorem textualCase (n : Nat) (e : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 15).take 4 = ["מחצה", "עונות", "ומחצה", "זכיות"] ∧
     (words.drop 34).take 10 = ["ואם", "לאו", "ורב", "חסד", "מטה", "כלפי", "חסד", "ועליהן", "אמר", "דוד"]) ∧
    (tilt n n e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  simp [tilt]

theorem consequence (f m : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 12).take 2 = ["ברוב", "עונות"] ∧
     (words.drop 14).take 5 = ["הכא", "מחצה", "עונות", "ומחצה", "זכיות"]) ∧
    (m < f → (¬ tilt f m false ∧ (tilt (f-1) m false ↔ f = m+1))) := by
  refine ⟨by decide, ?_⟩
  simp [tilt]
  omega

end Talmud.DavidAndBalancedMerits
