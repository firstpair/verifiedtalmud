import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 2:4:6. Ḥelbo extends the release from priestly and Levitical watches to the assembly.
MODEL: Measure people affected by the extension, accounting once for anyone simultaneously subject to both duties.
-/
namespace Talmud.AssemblyRelease
open Catalog

def test (v : Person) (watch assembly common total : Nat) := v=«rabbi-helbo» ∧ common≤watch ∧ common≤assembly ∧ total+common=watch+assembly

theorem criterion (w a c t : Nat) (h : test «rabbi-helbo» w a c t) :
    t-w=a-c ∧ (w=t ↔ a=c) := by
  simp [test] at * <;> grind

theorem boundary (w a c t : Nat) (h : test «rabbi-helbo» w a c t) :
    max w a≤t ∧ (t=w+a ↔ c=0) := by
  simp [test] at * <;> grind

end Talmud.AssemblyRelease
