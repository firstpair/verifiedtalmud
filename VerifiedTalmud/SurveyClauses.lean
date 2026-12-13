import VerifiedTalmud.Catalog

namespace Talmud.SurveyClauses
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 7:3:1.
MODELING: Two opposite contractual clauses. Use true for exact measurement. Model only the two listed orders, without filling in repeated clauses. Keep the separate boundary-description case outside this rule. -/

def result (p : Person) (first last final : Bool) :=
  p = «rabbi-shimon-b-nannas» ∧
  ((first = true ∧ last = false ∧ final = false) ∨
   (first = false ∧ last = true ∧ final = true))

theorem priority (a b x : Bool) :
    result «rabbi-shimon-b-nannas» a b x ↔ a ≠ b ∧ x = b := by
  cases a <;> cases b <;> cases x <;> simp [result]

theorem reversal (a b x : Bool) (h : result «rabbi-shimon-b-nannas» a b x) :
    result «rabbi-shimon-b-nannas» b a (!x) ∧ ¬ result «rabbi-shimon-b-nannas» b a x := by
  simp only [priority] at *
  cases a <;> cases b <;> cases x <;> simp_all

theorem noSymmetry :
    ¬ ∃ f : Bool → Bool → Bool, (∀ a b, f a b = f b a) ∧
      ∀ a b, a ≠ b → result «rabbi-shimon-b-nannas» a b (f a b) := by
  rintro ⟨f,e,h⟩
  have a := ((priority _ _ _).mp (h true false (by decide))).2
  have b := ((priority _ _ _).mp (h false true (by decide))).2
  rw [e,b] at a
  contradiction

end Talmud.SurveyClauses
