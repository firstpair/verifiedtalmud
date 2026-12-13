import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:3:3. Rabbi Yudan rejects an objection that would create co-wife status after death.
MODEL: Assume this is the only proposed source of a change from initial permission and encode the ban on creating that status later.
-/
namespace Talmud.PosthumousCowife
open Catalog

def test (v : Person) (i l n : Prop) := v=«rabbi-yudan» ∧ ((i ∧ ¬l → n) ∧ ¬n)

theorem criterion (i l n : Prop) (h : test «rabbi-yudan» i l n) (q : i) :
    l ∧ ¬n := by
  simp [test] at * <;> grind

theorem boundary (i l : Prop) :
    (∃ n : Prop, test «rabbi-yudan» i l n) ↔ (i → l) := by
  constructor
  · rintro ⟨n,q⟩
    simp [test] at q <;> grind
  · intro h
    exact ⟨False,by simp [test] <;> grind⟩

end Talmud.PosthumousCowife
