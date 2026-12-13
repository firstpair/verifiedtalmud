import VerifiedTalmud.Catalog
/-! 28b:4–6. Model the initial knowledge requirement under Ḥizkiyya’s distinction. Other conditions for liability are held fixed. -/
namespace Talmud.ImpurityIdentification
open Catalog

inductive Knowledge where | none | general | creeping | carcass deriving DecidableEq
def enough (p : Person) (k : Knowledge) :=
  k ≠ .none ∧ (k ≠ .general ∨ p = «rabbi-akiva»)
theorem difference (k : Knowledge) :
    (enough «rabbi-akiva» k ∧ ¬ enough «rabbi-eliezer-b-hyrcanus» k) ↔ k = .general := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  cases k <;> simp [enough,h]
theorem common (k : Knowledge) :
    (enough «rabbi-akiva» k ∧ enough «rabbi-eliezer-b-hyrcanus» k) ↔ k = .creeping ∨ k = .carcass := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  cases k <;> simp [enough,h]

end Talmud.ImpurityIdentification
