import VerifiedTalmud.Catalog
/-! The Gemara tests the proposed principle on the bull. The positive flag stands for the first listed choice. Assume two otherwise eligible options. The proposed priority is under challenge. The word first at 105a:1 completes the challenge at 104b:22. The two interpretations agree about the first option. -/
namespace Talmud.FirstInTheListOfBurntOfferings
open Catalog

def earlier : List String := ["אלא", "מעתה", "האומר", "הרי", "עלי", "עולה", "יביא", "בן", "בקר", "הואיל", "ופתח", "בו", "הכתוב"]
def later : List String := ["תחלה"]

abbrev first1905 (applyOrder : Bool) (ok : Bool → Prop) :=
  ∀ x, ok x ↔ (applyOrder = false ∨ x = true)

theorem textualCase (b : Bool) (ok : Bool → Prop) :
    (earlier.drop 6 ++ later = ["יביא","בן","בקר","הואיל","ופתח","בו","הכתוב","תחלה"]) ∧
    (first1905 b ok → (ok true ∧ (ok false ↔ b = false))) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨(h true).2 (Or.inr rfl), by simpa using h false⟩

theorem consequence (a b : Bool → Prop) (x : Bool) :
    (earlier.drop 9 ++ later = ["הואיל","ופתח","בו","הכתוב","תחלה"]) ∧
    (first1905 true a → first1905 false b → ((a x ↔ b x) ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  intro ha hb
  rw [ha x, hb x]
  simp

end Talmud.FirstInTheListOfBurntOfferings
