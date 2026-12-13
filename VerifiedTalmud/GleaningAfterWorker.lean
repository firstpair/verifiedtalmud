import VerifiedTalmud.Catalog
/-! 12a:8–9. RULING Compare the son’s gleaning under a wage contract and the three named shares. -/
namespace Talmud.GleaningAfterWorker
open Catalog

inductive Terms where | wage | half | third | quarter deriving DecidableEq
def mayGlean (p : Option Person) (t : Terms) :=
  t = .wage ∨ p = some «rabbi-yose-b-chalafta» ∨ p = some «shmuel-(amora)»

theorem adoption (t : Terms) : mayGlean (some «shmuel-(amora)») t ↔ mayGlean (some «rabbi-yose-b-chalafta») t := by
  simp [mayGlean]

theorem disputed (t : Terms) :
    (mayGlean (some «shmuel-(amora)») t ∧ ¬mayGlean none t) ↔
      t = .half ∨ t = .third ∨ t = .quarter := by cases t <;> simp [mayGlean]

end Talmud.GleaningAfterWorker
