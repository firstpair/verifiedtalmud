import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 9:3:11. Reish Lakish transmits the priority of the Land and Rabbi Simai answers the objection concerning teachers abroad.
MODEL: Order burial, arrival and restoration in the narrative only. Require restoration no earlier than arrival rather than original burial within the Land.
-/
namespace Talmud.DiasporaReturnSequence
open Catalog

def test (v w : Person) (b a r : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rebbi-simai» ∧ (b≤a ∧ a≤r)

theorem criterion (b a r : Nat) (q : test «rabbi-shimon-b-lakish» «rebbi-simai» b a r) :
    r-b=(a-b)+(r-a) ∧ (b=r ↔ b=a ∧ a=r) := by
  simp [test,«rabbi-shimon-b-lakish»,«rebbi-simai»] at * <;> grind

theorem boundary (b a r k : Nat) (q : test «rabbi-shimon-b-lakish» «rebbi-simai» b a r) :
    test «rabbi-shimon-b-lakish» «rebbi-simai» b (a+k) r ↔ k≤r-a := by
  simp [test,«rabbi-shimon-b-lakish»,«rebbi-simai»] at * <;> grind

end Talmud.DiasporaReturnSequence
