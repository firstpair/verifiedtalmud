import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDays
open Catalog

/- SOURCE: Jerusalem Nazir 3:1:1–3. Is testimony about a completed act
a license in advance? Jeremiah's analogy and the holiday objection.
MODELING: In the first model day thirty concerns the unspecified term.
Keep a later ruling distinct from the initial contrast of readings.
The recipient of Jeremiah's instruction and the variant attribution
at 1:3 are not resolved. The eighth and thirtieth days in the Sabbath
argument are the cited analogical tests, not two Nazirite durations. -/

structure Boundary where
  allowed : Prop
  effective : Prop

def instruction (judge : Person) (b : Boundary) :=
  judge = «rabbi-yirmeyah» ∧ b.allowed

def testimony (b : Boundary) := b.effective

theorem effectInsufficient (p : Prop) :
    ∃ b, testimony b ∧ (instruction «rabbi-yirmeyah» b ↔ p) ∧
      (b.allowed → b.effective) := by
  exact ⟨⟨p,True⟩,trivial,⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩,fun _ => trivial⟩

theorem strongerThanTestimony (b : Boundary)
    (sound : b.allowed → b.effective) :
    (testimony b ∧ ¬ instruction «rabbi-yirmeyah» b) ↔
    ¬ (b.allowed ↔ b.effective) := by
  unfold testimony instruction
  grind

-- For each cited milestone, would Sabbath make the preceding day
-- available? Only the first answer is directly reported.
inductive Milestone where | eighth | thirtieth
abbrev Practice := Milestone → Prop

def report (via source : Person) (f : Practice) :=
  via = «rebbi-helbo-b-huna» ∧ source = «rabbi-yochanan-b-napacha» ∧ f .eighth

def transferable (f : Practice) := f .eighth → f .thirtieth

theorem analogyCost (f : Practice)
    (h : report «rebbi-helbo-b-huna» «rabbi-yochanan-b-napacha» f) :
    transferable f ↔ f .thirtieth := by
  exact ⟨fun k => k h.2.2, fun ht _ => ht⟩

theorem silence (verdict : Prop) :
    ∃ f, report «rebbi-helbo-b-huna» «rabbi-yochanan-b-napacha» f ∧
      (f .thirtieth ↔ verdict) := by
  exact ⟨(fun | .eighth => True | .thirtieth => verdict),⟨rfl,rfl,trivial⟩,Iff.rfl⟩

theorem holidayObjection (f : Practice)
    (h : report «rebbi-helbo-b-huna» «rabbi-yochanan-b-napacha» f)
    (separate : ¬ f .thirtieth) :
    ¬ transferable f ∧ ∀ g : Practice, transferable g → g .eighth → g .thirtieth ≠ f .thirtieth := by
  refine ⟨fun law => separate ((analogyCost f h).mp law), ?_⟩
  intro g law ge eq
  exact separate (eq ▸ law ge)

-- Additional check from the sewing example: a rule 'after n' cannot
-- be treated as 'on n' merely by subtracting a common day.
def after (p : Person) (limit day : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ limit < day

theorem afterNotOn (d : Nat) :
    ((7 ≤ d ∧ ¬ after «rabbi-yochanan-b-napacha» 7 d) ∨
     (30 ≤ d ∧ ¬ after «rabbi-yochanan-b-napacha» 30 d)) ↔ d = 7 ∨ d = 30 := by
  simp only [after,eq_self,true_and]
  omega

end Talmud.ThirtyDays
