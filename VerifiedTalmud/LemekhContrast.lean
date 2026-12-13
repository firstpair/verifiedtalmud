import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 6:5:3. The passage uses Adah and Zillah in Lemekh's household to distinguish purposes. The juxtaposition with a general rule about fertility is challenged in 6:5:4.
MODEL: Test only the contrast in the homily. Represent the association with children as a role, not a biological fact or an exclusive biography.
-/
namespace Talmud.LemekhContrast
open Catalog

def contrast (husband first second : Person) (role : Person → Prop) :=
  husband = «lemekh1» ∧ first = «ada» ∧ second = «zillah» ∧ ¬ role first ∧ role second

theorem notUniform (r : Person → Prop) (h : contrast «lemekh1» «ada» «zillah» r) :
    ¬ ∃ p : Prop, ∀ wife, wife = «ada» ∨ wife = «zillah» → (r wife ↔ p) := by
  rintro ⟨p,eq⟩
  exact h.2.2.2.1 ((eq _ (Or.inl rfl)).mpr ((eq _ (Or.inr rfl)).mp h.2.2.2.2))

theorem noBiologicalInference (r : Person → Prop)
    (h : contrast «lemekh1» «ada» «zillah» r) :
    ∃ parent : Person → Prop, parent «ada» ∧ parent «zillah» ∧
      ¬ ∀ w, r w ↔ parent w := by
  exact ⟨fun _ => True,trivial,trivial,fun k => h.2.2.2.1 ((k _).mpr trivial)⟩

theorem possible : ∃ r, contrast «lemekh1» «ada» «zillah» r := by
  exact ⟨fun p => p = «zillah»,by simp [contrast, «ada», «zillah»]⟩

end Talmud.LemekhContrast
