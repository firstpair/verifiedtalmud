import VerifiedTalmud.Catalog
/-! Jerusalem Yoma 4:1:1,4. Boolean sides. At the intermediate stage
of mixing, the direct and reversed designations work; fixed ones fail.
Rabbi Yishmael addresses a different issue, the accompanying words. -/
namespace Talmud.DrawChoice
open Catalog
def allowed (f : Bool → Bool) := (∀ b, f b = b) ∨ (∀ b, f b = !b)

theorem responsive (f : Bool → Bool) : allowed f ↔ f false ≠ f true := by
  simp [allowed]; grind

theorem undo (f : Bool → Bool) (h : allowed f) (b : Bool) : f (f b) = b := by
  rcases h with h|h <;> simp [h]

theorem compose (f g : Bool → Bool) :
    allowed (fun b => g (f b)) ↔ allowed f ∧ allowed g := by
  simp only [responsive]
  cases a : f false <;> cases b : f true <;> simp [ne_comm]

theorem fixed (b : Bool) : ¬ allowed (fun _ => b) := by rw [responsive]; simp

-- An abbreviated formula suffices for Rabbi Yishmael. We do not
-- infer that adding the words disqualifies the offering.
def says (p : Option Person) (dedication offering : Prop) :=
  dedication ∧ (p = some «rabbi-yishmael-b-elisha» ∨ offering)

theorem difference (d o : Prop) :
    (says (some «rabbi-yishmael-b-elisha») d o ∧ ¬ says none d o) ↔ d ∧ ¬ o := by
  simp [says]; grind

theorem independent (f : Bool → Bool) (d o : Prop) :
    ((allowed f ∧ says (some «rabbi-yishmael-b-elisha») d o) ↔
      (allowed f ∧ says none d o)) ↔ (allowed f → d → o) := by
  simp [says]

theorem distinguish (d o : Prop) :
    (∃ f, allowed f ∧ says (some «rabbi-yishmael-b-elisha») d o ∧ ¬ says none d o) ↔ d ∧ ¬ o := by
  simp only [difference]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨id,Or.inl (fun _ => rfl),h⟩⟩
end Talmud.DrawChoice
