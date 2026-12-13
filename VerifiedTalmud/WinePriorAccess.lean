import VerifiedTalmud.Catalog
/-! 117a:11–15. DISTINCTION In coerced cases compare showing the property, carrying it after access and handing it across a river. -/
namespace Talmud.WinePriorAccess
open Catalog

inductive Situation where | point | wine | acrossRiver deriving DecidableEq
def handled (s : Situation) := s ≠ .point
def prior (s : Situation) := s = .wine
def liable (p : Person) (s : Situation) := p = «rav-ashi» ∧ handled s ∧ ¬prior s

theorem river (s : Situation) : liable «rav-ashi» s ↔ s = .acrossRiver := by
  cases s <;> simp [liable,handled,prior]

theorem exception (s : Situation) :
    (handled s ∧ ¬liable «rav-ashi» s) ↔ s = .wine := by
  cases s <;> simp [liable,handled,prior]

end Talmud.WinePriorAccess
