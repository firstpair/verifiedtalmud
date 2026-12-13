import VerifiedTalmud.Catalog

namespace Talmud.VesselChecks
open Catalog

/- SOURCE: Jerusalem Niddah 2:1:3,6–7. Tabitha's report isolates one
amphora. Model a run of completed vessels between two checks. No
claim about physical contamination or medical testing. Separately,
Hama's question preserves two classifications of an uncertain mark. -/

def exposed (done latest i : Nat) := done < i ∧ i ≤ latest

def account (speaker hearer : Person) (done latest : Nat) :=
  speaker = «tabitha-of-rabban-gamliel» ∧ hearer = «rabban-gamliel» ∧ latest = done+1

theorem onlyThis (d n : Nat) (h : account «tabitha-of-rabban-gamliel» «rabban-gamliel» d n)
    (i : Nat) : exposed d n i ↔ i = n := by
  unfold exposed
  unfold account at h
  omega

theorem adjacentNecessary (d n : Nat) (hn : d < n) :
    (∀ i, exposed d n i → i = n) ↔ account «tabitha-of-rabban-gamliel» «rabban-gamliel» d n := by
  constructor
  · intro h
    exact ⟨rfl,rfl,(h (d+1) ⟨by omega, by omega⟩).symm⟩
  · exact fun h i => (onlyThis d n h i).mp

theorem missedChecks (d n missed : Nat)
    (h : account «tabitha-of-rabban-gamliel» «rabban-gamliel» d n)
    (valid : missed ≤ d) (i : Nat) :
    (exposed (d-missed) n i ∧ ¬ exposed d n i) ↔ d-missed < i ∧ i ≤ d := by
  unfold exposed
  unfold account at h
  omega

-- In the answer to Hama, Ishmael reports his father and Rabbi.
inductive Finding where | stain | sighting deriving DecidableEq
def answer (asker respondent authority : Person) (f : Finding) :=
  asker = «rebbi-hama-the-father-of-rebbi-hoshaia» ∧ respondent = «rabbi-yishmael-b-yose» ∧
  ((authority = «rabbi-yose-b-chalafta» ∧ f = .stain) ∨
    (authority = rabi ∧ f = .sighting))

theorem noCommonFinding :
    ¬ ∃ f, answer «rebbi-hama-the-father-of-rebbi-hoshaia» «rabbi-yishmael-b-yose»
      «rabbi-yose-b-chalafta» f ∧
      answer «rebbi-hama-the-father-of-rebbi-hoshaia» «rabbi-yishmael-b-yose» rabi f := by
  simp [answer,«rabbi-yose-b-chalafta»,rabi]

theorem attribution (a : Person) :
    answer «rebbi-hama-the-father-of-rebbi-hoshaia» «rabbi-yishmael-b-yose» a .stain ↔
      a = «rabbi-yose-b-chalafta» := by
  simp [answer]

end Talmud.VesselChecks
