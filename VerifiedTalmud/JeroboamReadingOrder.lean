import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:1:4. Jeroboam anticipates the local king’s precedence and regards both a second reading and omission as dishonor.
MODEL: Use the two alternatives in the narrative and distinguish first place from any participation. The valuation is attributed to Jeroboam alone.
-/
namespace Talmud.JeroboamReadingOrder
open Catalog

def test (v : Person) (localFirst reads honored : Prop) := v=«yerovam-(son-of-nebat)» ∧ (honored ↔ reads ∧ ¬localFirst)

theorem criterion (l r h : Prop) (k : test «yerovam-(son-of-nebat)» l r h) (x : l) :
    ¬h ∧ test «yerovam-(son-of-nebat)» l (¬r) False := by
  simp [test] at * <;> grind

theorem boundary (l : Prop) :
    (∃ r : Prop, test «yerovam-(son-of-nebat)» l r True) ↔ ¬l := by
  constructor
  · rintro ⟨r,k⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨True,by simp [test,h]⟩

end Talmud.JeroboamReadingOrder
