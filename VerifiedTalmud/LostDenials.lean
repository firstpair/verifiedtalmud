import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 5:1:4. Ben Azzai's triad initially concerns knowledge. Mana shifts the varying facts to denials while knowledge stays complete.
MODEL: use two bits for the object and its finder. This distinguishes two readings of the report without settling liability.
-/
namespace Talmud.LostDenials
open Catalog

def knowledge (v : Person) (item finder : Prop) :=
  v = «shimon-b-azzai» ∧
    ((item ∧ finder) ∨ (item ∧ ¬finder) ∨ (¬item ∧ ¬finder))

def denied (v : Person) (item finder : Prop) :=
  v = «shimon-b-azzai» ∧
    ((item ∧ finder) ∨ (¬item ∧ finder) ∨ (item ∧ ¬finder))

theorem consistency (i f : Prop) :
    knowledge «shimon-b-azzai» i f ↔ (f → i) := by
  simp [knowledge]
  grind

theorem mismatch (a b : Prop) :
    ¬(knowledge «shimon-b-azzai» a b ↔ denied «shimon-b-azzai» a b) ↔ ¬a := by
  simp [knowledge,denied]
  grind

theorem recode (a b : Prop) :
    (knowledge «shimon-b-azzai» a b ↔ denied «shimon-b-azzai» a (¬b)) ∧
    ¬(∀ x y, knowledge «shimon-b-azzai» x y ↔ denied «shimon-b-azzai» (¬x) (¬y)) := by
  simp [knowledge,denied]
  constructor
  · grind
  · exact ⟨True,True,by simp⟩

end Talmud.LostDenials
