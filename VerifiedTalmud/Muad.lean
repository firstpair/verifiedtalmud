import VerifiedTalmud.Damages

/-!
# How an ox becomes muad (Mishnah Bava Kamma 2:4)

"Which is tam and which is muad?  Muad: any about which they testified for
three days ... the words of Rabbi Yehuda.  Rabbi Meir says: muad is one about
which they testified three times."

MODELING: a goring record is the list of days (numbered arbitrarily) on which
witnessed gorings occurred, one entry per goring.  Reversion from muad back to
tam, which the same Mishnah also disputes, is not modeled, and neither is the
Gemara's question whether the three days warn the ox or its owner (BK 24a).
-/

namespace Talmud.BavaKamma

/-- One entry per witnessed goring: the day it happened. -/
abbrev Record := List Nat

/-- The number of different days on which the ox gored. -/
def distinctDays : Record → Nat
  | []      => 0
  | d :: ds => if d ∈ ds then distinctDays ds else distinctDays ds + 1

/-- DISPUTE, Mishnah BK 2:4. -/
inductive MuadRule
  | meir    -- three gorings, even on a single day
  | yehuda  -- gorings on three days
  deriving DecidableEq, Repr

def isMuad : MuadRule → Record → Prop
  | .meir,   r => 3 ≤ r.length
  | .yehuda, r => 3 ≤ distinctDays r

instance (m : MuadRule) (r : Record) : Decidable (isMuad m r) := by
  cases m <;> simp only [isMuad] <;> infer_instance

def status (m : MuadRule) (r : Record) : Status :=
  if isMuad m r then .muad else .tam

theorem distinctDays_le_length (r : Record) : distinctDays r ≤ r.length := by
  induction r with
  | nil => simp [distinctDays]
  | cons d ds ih => simp only [distinctDays, List.length_cons]; split <;> omega

/-- Whatever is muad for Rabbi Yehuda is muad for Rabbi Meir. -/
theorem yehuda_muad_imp_meir_muad (r : Record) (h : isMuad .yehuda r) : isMuad .meir r := by
  have := distinctDays_le_length r
  simp only [isMuad] at *; omega

/-- The converse fails.  Three gorings on one day is the case Rabbi Meir argues
from at BK 24a: "if it is liable when its gorings are spread out, all the more
so when they come close together." -/
theorem three_in_one_day : isMuad .meir [1, 1, 1] ∧ ¬ isMuad .yehuda [1, 1, 1] := by
  decide

/-- Gorings on three different days make the ox muad for everyone. -/
theorem three_days_muad_for_all (m : MuadRule) : isMuad m [1, 2, 3] := by
  cases m <;> decide

/-- Fewer than three gorings never suffice, for anyone. -/
theorem fewer_than_three_is_tam (m : MuadRule) (r : Record) (h : r.length < 3) :
    status m r = .tam := by
  have := distinctDays_le_length r
  have hn : ¬ isMuad m r := by cases m <;> simp only [isMuad] <;> omega
  simp [status, hn]

/-- The dispute has consequences in money.  An ox has gored three times in one
day and now gores a fourth time in the public domain: Rabbi Meir's court awards
full damage, Rabbi Yehuda's half. -/
theorem meir_yehuda_differ_in_payment (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.keren (status .meir [1, 1, 1]), .publicDomain, v, h⟩ = .full ∧
    liability o ⟨.keren (status .yehuda [1, 1, 1]), .publicDomain, v, h⟩ = .half := by
  have h1 : status .meir [1, 1, 1] = .muad := by decide
  have h2 : status .yehuda [1, 1, 1] = .tam := by decide
  simp [h1, h2, liability]

end Talmud.BavaKamma
