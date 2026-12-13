import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 8:6:2. Resh Lakish’s full compensation principle is illustrated with a gold-pound assessment.
MODEL: For a quantified shame award compare the balance after partial compensation. Use common weight units and treat the reported award as the full assessment, without converting other tariffs.
-/
namespace Talmud.ElderFullIndemnity
open Catalog

def test (v : Person) (a p x : Nat) := v=«rabbi-shimon-b-lakish» ∧ (p≤a ∧ p+x=a)

theorem criterion (a p x : Nat) (q : test «rabbi-shimon-b-lakish» a p x) :
    x=a-p ∧ (x=0 ↔ p=a) := by
  simp [test] at * <;> grind

theorem boundary (a p x k : Nat) (q : test «rabbi-shimon-b-lakish» a p x) :
    test «rabbi-shimon-b-lakish» a (p+k) (x-k) ↔ k≤x := by
  simp [test] at * <;> grind

end Talmud.ElderFullIndemnity
