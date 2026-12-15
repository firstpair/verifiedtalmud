import VerifiedTalmud.Catalog
/-! 35a:18. Restrict the domain to the four categories named here and hold the other conditions constant. The epithet case is a counterexample to limiting liability to the name category. -/
namespace Talmud.HeavenEarthAndTheOathByAnEpithet
open Catalog

def words : List String := ["בשמים", "ובארץ", "הרי", "אלו", "פטורין", "באלף", "דלת", "ביוד", "הי", "בשדי", "בצבאות", "בחנון", "ורחום", "בארך", "אפים", "ברב", "חסד", "ובכל", "הכנויין", "הרי", "אלו", "חייבין"]

inductive Form where | heaven | earth | name | epithet deriving DecidableEq
abbrev liable (f : Form) := f = .name ∨ f = .epithet

theorem textualCase (f : Form) :
    ((words.drop 0).take 5 = ["בשמים", "ובארץ", "הרי", "אלו", "פטורין"]) ∧
    (¬ liable f ↔ f = .heaven ∨ f = .earth) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 5).take 4 = ["באלף", "דלת", "ביוד", "הי"] ∧
     (words.drop 17).take 5 = ["ובכל", "הכנויין", "הרי", "אלו", "חייבין"]) ∧
    (liable .epithet ∧ Form.epithet ≠ Form.name ∧ liable .name) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeavenEarthAndTheOathByAnEpithet
