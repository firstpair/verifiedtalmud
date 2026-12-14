import VerifiedTalmud.Catalog

namespace Talmud.NoTimeForAtonement
open Catalog

/- SOURCE: Keritot 7a:20–22.
MODELING: Test Rava's challenge with a hypothetical need for a later daylight tick. Count last as the exclusive end of the person's available time. -/

def opportunity (act : Nat) (sunset : Nat) (last : Nat) := ∃ n : Nat, act<n ∧ n<sunset ∧ n<last

def continuous (p : Person) (act : Nat) (sunset : Nat) (last : Nat) := p=rava ∧ act<sunset ∧ act<last

theorem failureCases (act : Nat) (sunset : Nat) (last : Nat) : continuous rava act sunset last → (¬opportunity act sunset last ↔ sunset=act+1 ∨ last=act+1) := by
  unfold continuous opportunity
  intro h
  constructor
  · intro g; apply Classical.byContradiction; intro e; exact g ⟨act+1, by grind⟩
  · grind

theorem jointPostponement (act : Nat) (sunset : Nat) (last : Nat) : continuous rava act sunset last → opportunity act (sunset+1) (last+1) := by
  unfold continuous opportunity
  intro h
  exact ⟨act+1, by grind⟩

end Talmud.NoTimeForAtonement
