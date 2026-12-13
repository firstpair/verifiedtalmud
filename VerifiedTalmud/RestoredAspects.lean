import VerifiedTalmud.Catalog

namespace Talmud.RestoredAspects
open Catalog
set_option autoImplicit false

def recovered (p q : Person) (a b c : Nat) := p=«rabi» ∧ q=«rabbi-chiyya» ∧ a≤13 ∧ b≤13 ∧ c≤a ∧ c≤b ∧ a+b=13+c

theorem missing (b c : Nat) (h : recovered «rabi» «rabbi-chiyya» 7 b c) : b=6+c ∧ c≤7 := by
  have distinct : «rabi» ≠ «rabbi-chiyya» := by decide
  unfold recovered at *
  grind

theorem unique (a b c : Nat) (h : recovered «rabi» «rabbi-chiyya» a b c) : (b=13-a ↔ c=0) ∧ 13-b=a-c := by
  have distinct : «rabi» ≠ «rabbi-chiyya» := by decide
  unfold recovered at *
  grind

end Talmud.RestoredAspects
