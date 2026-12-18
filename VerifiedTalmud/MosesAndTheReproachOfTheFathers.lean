import VerifiedTalmud.Catalog
import VerifiedTalmud.ChairInference
/-! 32a:18. Moses continues speaking from 32a:17. His objection imagines his ancestors faulting a leader for seeking his own greatness while failing to plead for the people. Under the preceding three-support analogy a single support already fails. Even with that threshold fixed, pleading for mercy changes whether the imagined accusation fits a leader seeking greatness. -/
namespace Talmud.MosesAndTheReproachOfTheFathers
open Catalog

def words : List String := ["ולא", "עוד", "אלא", "שיש", "בי", "בושת", "פנים", "מאבותי", "עכשיו", "יאמרו", "ראו", "פרנס", "שהעמיד", "עליהם", "בקש", "גדולה", "לעצמו", "ולא", "בקש", "עליהם", "רחמים:"]

abbrev reproach1487 (greatness mercy : Bool) := greatness && !mercy

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 4 = ["שיש", "בי", "בושת", "פנים"]) else
  false

theorem textualCase (g m : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 10).take 11 = ["ראו", "פרנס", "שהעמיד", "עליהם", "בקש", "גדולה", "לעצמו", "ולא", "בקש", "עליהם", "רחמים:"]) ∧
    (reproach1487 g m = true ↔ g = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence (n : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 0).take 8 = ["ולא", "עוד", "אלא", "שיש", "בי", "בושת", "פנים", "מאבותי"]) ∧
    (¬ Talmud.ChairInference.test «moses» n 3 → ¬ Talmud.ChairInference.test «moses» n 1 ∧ reproach1487 true false ≠ reproach1487 true true) := by
  refine ⟨by decide, ?_⟩
  intro h
  have weak := Talmud.ChairInference.weaker n 1 h (by decide)
  exact ⟨by grind, by decide⟩

end Talmud.MosesAndTheReproachOfTheFathers
