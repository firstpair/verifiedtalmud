import VerifiedTalmud.Catalog

namespace Talmud.DanielAndCompanions
open Catalog

/- SOURCE: Megillah 3a:11–12.
MODELING: Model the passage’s two criteria of distinction for these four figures only. Preserve alternative attributions of the identification without choosing one. -/

def prophet (q : Person) := q=«haggai» ∨ q=«zechariah» ∨ q=«malachi»

def sees (q : Person) := q=«daniel»

def dominates (a b : Person) := (prophet b → prophet a) ∧ (sees b → sees a)

theorem incomparableMerits (q : Person) : prophet q → ¬dominates «daniel» q ∧ ¬dominates q «daniel» := by
  unfold dominates prophet sees at *
  have h : ¬(«daniel»=«haggai» ∨ «daniel»=«zechariah» ∨ «daniel»=«malachi») := by decide
  grind

theorem noJointMaximum  : ¬∃ q : Person, dominates q «daniel» ∧ dominates q «haggai» := by
  unfold dominates prophet sees
  have h : ¬(«daniel»=«haggai» ∨ «daniel»=«zechariah» ∨ «daniel»=«malachi») := by decide
  grind

end Talmud.DanielAndCompanions
