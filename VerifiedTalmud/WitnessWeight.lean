import VerifiedTalmud.Catalog
/-! 32a:2. The revised formulation attributed to Nehemiah for one-witness contexts. Only the three expressly compared configurations. -/
namespace Talmud.WitnessWeight
open Catalog

inductive Side where
  | women
  | men
  deriving DecidableEq

def described (pair single : Side) := pair = .women ∨ single = .men
def outweigh (p : Person) (pair single : Side) :=
  p = «rabbi-nehemiyah» ∧ ((pair = .women ∧ single = .women) ∨ (pair = .men ∧ single = .men))

theorem equalGroups (a b : Side) : outweigh «rabbi-nehemiyah» a b ↔ a = b := by
  cases a <;> cases b <;> simp [outweigh]

theorem exceptionCase (a b : Side) : described a b ∧ ¬ outweigh «rabbi-nehemiyah» a b ↔ a = .women ∧ b = .men := by
  cases a <;> cases b <;> simp [described,equalGroups]

end Talmud.WitnessWeight
