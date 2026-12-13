import VerifiedTalmud.Catalog
/-! Avodah Zarah 2b:2–8. Compare Rome preceding Persia with
Rav Hisda’s order of hearings. Use discrete slots. Encode priority only,
leaving the two explanations for royal precedence independent. -/
namespace Talmud.AudienceOrder
open Catalog

inductive Audience where | king | community | rome | persia
open Audience
def order (p : Person) (a b : Audience) :=
  (p = «rav-chisda» ∧ a = king ∧ b = community) ∨ (p = «rabbi-yochanan-b-napacha» ∧ a = rome ∧ b = persia)
def respects (p : Person) (time : Audience → Nat) :=
  ∀ a b, order p a b → time a < time b
theorem human (t : Audience → Nat) : respects «rav-chisda» t ↔ t king < t community := by
  simp [respects,order,show «rav-chisda» ≠ «rabbi-yochanan-b-napacha» by decide]
theorem first (t : Audience → Nat) : respects «rabbi-yochanan-b-napacha» t ↔ t rome < t persia := by
  simp [respects,order,show «rabbi-yochanan-b-napacha» ≠ «rav-chisda» by decide]
theorem analogy (t : Audience → Nat) (d : Nat) (h : t rome = t king + d)
    (k : t persia = t community + d) : respects «rav-chisda» t ↔ respects «rabbi-yochanan-b-napacha» t := by
  rw [human,first]
  omega
theorem notSimultaneous (t : Audience → Nat) (h : respects «rav-chisda» t) : t king ≠ t community :=
  Nat.ne_of_lt ((human t).mp h)

end Talmud.AudienceOrder
