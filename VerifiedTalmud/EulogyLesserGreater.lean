import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:5:5. Rabbi Levi argues from Joseph’s brothers to the loss of Rabbi Simon bar Zevid.
MODEL: Reconstruct the a fortiori as an ordinal comparison of grounds for dismay, with common threshold t. The comparison is an explicit assumption rather than a psychological measurement.
-/
namespace Talmud.EulogyLesserGreater
open Catalog

def test (v w : Person) (a b t : Nat) := v=«rabbi-levi» ∧ w=«rebbi-simeon-b-zevida» ∧ (a≤b ∧ t≤a)

theorem criterion (a b t : Nat) (q : test «rabbi-levi» «rebbi-simeon-b-zevida» a b t) :
    t≤b ∧ b-t=(a-t)+(b-a) := by
  simp [test,«rabbi-levi»,«rebbi-simeon-b-zevida»] at * <;> grind

theorem boundary (a b t : Nat) (h : a≤b) :
    t≤b ∧ ¬test «rabbi-levi» «rebbi-simeon-b-zevida» a b t ↔ a<t ∧ t≤b := by
  simp [test,«rabbi-levi»,«rebbi-simeon-b-zevida»] at * <;> grind

end Talmud.EulogyLesserGreater
