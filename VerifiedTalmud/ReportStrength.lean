import VerifiedTalmud.Catalog

namespace Talmud.ReportStrength
open Catalog

/- SOURCE: Yevamot 60b:14–18.
MODELING: Model Jacob bar Idi’s explicit report separately from Safra’s inference. Represent the objection and reply as a hypothesis that an after-the-fact exception requires a status that can arise during the marriage. This is a test of the passage’s reasoning, not a general law. -/

def scope (p : Person) (direct retained canArise : Prop) :=
  (p = «rabbi-yaakov-b-idi» ∧ direct) ∨ (p = «rav-safra» ∧ retained ∧ ¬ canArise)
def eligibleModel (initial retained canArise : Prop) :=
  (retained ∧ ¬initial) → canArise

theorem explicitGap (d r c : Prop) :
    (scope «rabbi-yaakov-b-idi» d r c ∧ ¬scope «rav-safra» d r c)
    ↔ d ∧ (¬r ∨ c) := by
  have h : «rabbi-yaakov-b-idi» ≠ «rav-safra» := by decide
  unfold scope
  grind

theorem inference (d r initial c : Prop)
    (h : scope «rav-safra» d r c) (link : eligibleModel initial r c) : initial := by
  have k : «rav-safra» ≠ «rabbi-yaakov-b-idi» := by decide
  unfold scope at h
  unfold eligibleModel at link
  grind

theorem boundary (d c : Prop) :
    scope «rav-safra» d True c ↔
    ∀ initial : Prop, eligibleModel initial True c → initial := by
  constructor
  · exact fun h _ m => inference _ _ _ _ h m
  · intro k
    refine Or.inr ⟨rfl,trivial,?_⟩
    exact fun a => k False (fun _ => a)

theorem distinction (d : Prop) :
    eligibleModel False True True ∧ ¬ scope «rav-safra» d True True ∧
    scope «rav-safra» d True False := by
  have h : «rav-safra» ≠ «rabbi-yaakov-b-idi» := by decide
  simp [eligibleModel,scope,h]

end Talmud.ReportStrength
