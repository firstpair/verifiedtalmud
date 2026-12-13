import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 46b:17. Yose son of Ḥanina reads settlement as following Adam’s designation and nonsettlement as following its absence.
MODEL: Represent the two stated implications without claims about travel or historical geography.
-/
namespace Talmud.AdamSettlementReading
open Catalog

def test (v : Person) (designator : Person) (decree settled : Nat → Prop) := v=«rabbi-yose-b-chanina» ∧ designator=«adam» ∧ ∀ i, (decree i → settled i) ∧ (¬decree i → ¬settled i)

theorem criterion (a b : Nat → Prop) (_h : test «rabbi-yose-b-chanina» «adam» a b) :
    ∀ i, b i ↔ a i := by
  simp [test,«rabbi-yose-b-chanina»,«adam»] at * <;> grind

theorem boundary (a b c : Nat → Prop) (_h : test «rabbi-yose-b-chanina» «adam» a c) (_k : test «rabbi-yose-b-chanina» «adam» b c) :
    ∀ i, a i ↔ b i := by
  simp [test,«rabbi-yose-b-chanina»,«adam»] at * <;> grind

end Talmud.AdamSettlementReading
