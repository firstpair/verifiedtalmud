import VerifiedTalmud.Catalog
/-! Jerusalem Niddah 2:3:1–3. Scope is the later interval of the
Mishnah. Keep the partner’s ritual status distinct from whether counting
is disturbed. The final analogy concerns the case of the stain. -/
namespace Talmud.LaterInterval
open Catalog

inductive Case where | later | stain
open Case
def extendsTo (view : Option Person) (c : Case) :=
  view = some «rabbi-akiva» ∨ (view = none ∧ c = stain)
theorem difference (c : Case) :
    extendsTo (some «rabbi-akiva») c ∧ ¬extendsTo none c ↔ c = later := by
  cases c <;> simp [extendsTo]
theorem agreement (c : Case) :
    (extendsTo (some «rabbi-akiva») c ↔ extendsTo none c) ↔ c = stain := by
  simp [extendsTo]
def comparison (p : Person) (v : Option Person) (c : Case) (disrupted : Bool) :=
  p = «rabbi-yochanan-b-napacha» ∧ extendsTo v c ∧ disrupted = false
theorem parallel (b : Bool) :
    comparison «rabbi-yochanan-b-napacha» none stain b ↔ comparison «rabbi-yochanan-b-napacha» (some «rabbi-akiva») later b := by
  simp [comparison,extendsTo]
theorem independent :
    ¬∀ b, comparison «rabbi-yochanan-b-napacha» (some «rabbi-akiva») later b → b = true := by
  intro h
  have := h false (by simp [comparison,extendsTo])
  contradiction

end Talmud.LaterInterval
