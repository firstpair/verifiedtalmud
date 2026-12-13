import VerifiedTalmud.Catalog

namespace Talmud.BaileeAnalogy
open Catalog

/- SOURCE: Bava Kamma 107b:10–11.
MODELING: Test two competing analogies for the same misappropriation oath. Liability refers to double payment. Do not decide which analogy governs. -/

def analog (p : Person) (possession neglect result : Prop) := (p=«rav-nachman-b-yaakov» ∧ (result ↔ possession)) ∨ (p=«rav-sheshet» ∧ (result ↔ neglect))

theorem agree (a b c : Prop) (h : analog «rav-nachman-b-yaakov» a b c) (k : analog «rav-sheshet» a b c) : a ↔ b := by
  have ne : «rav-nachman-b-yaakov» ≠ «rav-sheshet» := by decide
  unfold analog at *; grind

theorem conflict (a b : Prop) (h : analog «rav-nachman-b-yaakov» True False a) (k : analog «rav-sheshet» True False b) : a ∧ ¬b := by
  have ne : «rav-nachman-b-yaakov» ≠ «rav-sheshet» := by decide
  unfold analog at *; grind

end Talmud.BaileeAnalogy
