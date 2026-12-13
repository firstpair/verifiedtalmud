import VerifiedTalmud.Catalog
/-! 31a:1–2. For wood available before the festival, vary enclosure and collection only. -/
namespace Talmud.KindlingOverlap
open Catalog

def mishnah (inside piled : Bool) := inside = true ∨ piled = true
def report (p : Person) (inside piled : Bool) := p = «shmuel-(amora)» ∧ inside = true ∧ piled = true
theorem inclusion (a b : Bool) (h : report «shmuel-(amora)» a b) : mishnah a b := Or.inl h.2.1
theorem strict (a b : Bool) : (mishnah a b ∧ ¬ report «shmuel-(amora)» a b) ↔ a ≠ b := by
  cases a <;> cases b <;> simp [mishnah,report]

end Talmud.KindlingOverlap
