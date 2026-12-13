import VerifiedTalmud.Catalog

namespace Talmud.SownAreaThreshold
open Catalog

/- SOURCE: Eruvin 23b:15.
MODELING: Use the initial qualification by Rav Huna son of Rav Yehoshua, restricted to the majority-sown issue. Limit stands for two beit seah. The statement is being examined, not treated as final. -/

def bar (p : Person) (sown : Nat) (rest : Nat) (limit : Nat) := p=«rav-huna-b-r-yehoshua» ∧ rest<sown ∧ limit<sown

theorem combinedCutoff (sown : Nat) (rest : Nat) (limit : Nat) : bar «rav-huna-b-r-yehoshua» sown rest limit ↔ max rest limit<sown := by
  simp [bar] <;> omega

theorem additionalSowing (sown : Nat) (rest : Nat) (limit : Nat) (addition : Nat) : sown≤rest → sown≤limit → (bar «rav-huna-b-r-yehoshua» (sown+addition) rest limit ↔ rest-sown<addition ∧ limit-sown<addition) := by
  unfold bar at *
  grind

end Talmud.SownAreaThreshold
