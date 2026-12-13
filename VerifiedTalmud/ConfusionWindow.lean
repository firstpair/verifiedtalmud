import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 60b:1-2. Rav Yosef treats confusion of today with one day as directional.
MODEL: Use a twenty-four-hour day from nightfall. Model only premature release caused by substituting the earlier expiry for the longer restriction.
-/
namespace Talmud.ConfusionWindow
open Catalog

def test (v : Person) (start elapsed : Nat) := v=«rav-yosef-b-chiyya» ∧ start<24 ∧ 24≤start+elapsed ∧ elapsed<24

theorem length (s : Nat) (h : s<24) :
    24-(24-s)=s ∧ ((∃ e, test «rav-yosef-b-chiyya» s e) ↔ 0<s) := by
  constructor
  · omega
  · constructor
    · rintro ⟨e,p⟩; unfold test at p; omega
    · intro p; exact ⟨24-s,by simp [test]; omega⟩

theorem asymmetric (s e : Nat) (h : test «rav-yosef-b-chiyya» s e) :
    ¬(24≤e ∧ e<24-s) ∧ 24-s≤e := by
  simp [test] at * <;> omega

end Talmud.ConfusionWindow
