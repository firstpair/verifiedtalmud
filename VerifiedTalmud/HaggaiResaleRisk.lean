import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:1:17. Rabbi Ḥaggai distinguishes the resale risk for cloth from wine, whose proposed price excludes the value of prohibited wine.
MODEL: Model the proposed concession by exact subtraction and absence of customary repurchase. Test that explanation only, without extending permission to other goods.
-/
namespace Talmud.HaggaiResaleRisk
open Catalog

def test (v : Person) (total forbidden price : Nat) (repurchase : Prop) := v=«rabbi-haggai» ∧ ¬repurchase ∧ forbidden+price=total

theorem criterion (t f : Nat) (r : Prop) :
    (∃ p, test «rabbi-haggai» t f p r) ↔ f≤t ∧ ¬r := by
  constructor
  · rintro ⟨p,k⟩
    simp [test] at k <;> grind
  · intro h
    exact ⟨t-f,by simp [test,h.2] <;> omega⟩

theorem boundary (t f p a : Nat) (r : Prop) (h : test «rabbi-haggai» t f p r) :
    test «rabbi-haggai» (t+a) (f+a) p r ∧ ¬test «rabbi-haggai» (t+a) (f+a) p True := by
  simp [test] at * <;> grind

end Talmud.HaggaiResaleRisk
