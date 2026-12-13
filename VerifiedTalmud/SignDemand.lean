import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 11:6:3. The request by Hezekiah to Isaiah is challenged as an exceptional case.
MODEL: Test whether a demand follows either from a general requirement or from the exceptional subject. No allocation of the two unnamed sides.
-/
namespace Talmud.SignDemand
open Catalog

def explains (asker prophet : Person) (general special : Prop) :=
  asker=«hezekiah» ∧ prophet=«isaiah» ∧ (general ∨ special)

theorem inference (s : Prop) :
    (∀ g, explains «hezekiah» «isaiah» g s → g) ↔ ¬s := by
  constructor
  · intro h x; exact h False ⟨rfl,rfl,Or.inr x⟩
  · intro h g a; exact a.2.2.resolve_right h

theorem ambiguous :
    ∃ g h, (¬(g ↔ h)) ∧ explains «hezekiah» «isaiah» g True ∧ explains «hezekiah» «isaiah» h True := by
  exact ⟨True,False,by simp [explains]⟩

end Talmud.SignDemand
