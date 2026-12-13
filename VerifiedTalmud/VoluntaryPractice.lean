import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 26b:10. The Gemara permits voluntary stringency to explain the two requests to bring refreshments to the sukkah.
MODEL: An observed request may reflect either a common duty or a voluntary choice. Test a uniform duty only as a hypothesis.
-/
namespace Talmud.VoluntaryPractice
open Catalog

def explains (v : Person) (duty : Prop) (voluntary : Person → Prop) :=
  duty ∨ voluntary v

theorem both (d : Prop) (f : Person → Prop) :
    explains «rabban-yochanan-b-zakkai» d f ∧ explains «rabban-gamliel» d f ↔ d ∨ (f «rabban-yochanan-b-zakkai» ∧ f «rabban-gamliel») := by
  simp [explains]; grind

theorem nonidentification :
    ¬(∀ d f, explains «rabban-yochanan-b-zakkai» d f → explains «rabban-gamliel» d f → d) := by
  intro h; exact h False (fun _ => True) (Or.inr trivial) (Or.inr trivial)

end Talmud.VoluntaryPractice
