import VerifiedTalmud.Catalog

namespace Talmud.SuspendedStatus
open Catalog

/- SOURCE: Jerusalem Niddah 1:6:5. Conditional test of the
three-way correspondence reported by Eleazar in Hoshaia's name.
The text challenges its scope. The final exchange addresses a
separate difficulty by changing the scope of a clause. -/

inductive Duty where | due | unsure | exempt deriving DecidableEq
inductive Food where | affected | suspended | clear deriving DecidableEq

def link (via : Person) (d : Duty) (f : Food) :=
  via = «rabbi-elazar-b-pedat» ∧
  f = match d with
  | .due => .affected
  | .unsure => .suspended
  | .exempt => .clear

theorem recover (x y : Duty) (f : Food)
    (a : link «rabbi-elazar-b-pedat» x f) (b : link «rabbi-elazar-b-pedat» y f) :
    x = y := by
  cases x <;> cases y <;> simp_all [link]

theorem suspension (d : Duty) (f : Food) (h : link «rabbi-elazar-b-pedat» d f) :
    (f ≠ .affected ∧ f ≠ .clear) ↔ d = .unsure := by
  cases d <;> simp_all [link]

theorem clearChallenge (d : Duty) :
    ¬ link «rabbi-elazar-b-pedat» d .clear ↔ d ≠ .exempt := by
  cases d <;> simp [link]

-- Ezra's proposal would assign the later clause to an irregular case.
def proposal (speaker : Person) (laterRegular : Prop) :=
  speaker = «rabbi-ezra» ∧ ¬ laterRegular

def split (speaker : Person) (earlier later : Prop) :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧ earlier ∧ ¬ later

-- Encode only the two replies reported here. The second treats the
-- entire unit as regular and invokes disagreement with Judah.
def reply (target : Person) (earlier later disagrees : Prop) :=
  target = «bar-pedaiah» ∧
    (split «rebbi-yose-b-rebbu-abun» earlier later ∨ (earlier ∧ later ∧ disagrees))

theorem commonReading (earlier later : Prop) (h : earlier) :
    proposal «rabbi-ezra» later ↔ split «rebbi-yose-b-rebbu-abun» earlier later := by
  simp [proposal,split,h]

theorem replyCriterion (earlier later disagrees : Prop) :
    reply «bar-pedaiah» earlier later disagrees ↔
      earlier ∧ (later → disagrees) := by
  unfold reply split
  grind

theorem withoutDisagreement (earlier later : Prop) :
    reply «bar-pedaiah» earlier later False ↔
      earlier ∧ proposal «rabbi-ezra» later := by
  rw [replyCriterion]
  simp [proposal]

end Talmud.SuspendedStatus
