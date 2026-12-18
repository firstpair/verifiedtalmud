import VerifiedTalmud.Courts

/-!
# Two measures of a majority, Horayot 5a and Jerusalem Horayot 1:6–8

SOURCE: 5a:8,17–18 gives six tribes constituting a majority of the
population, or seven even without one. משמו is read as Rabbi Meir in
the Davidson translation. Jerusalem 1:7:2 explicitly rules out five
despite a population majority. The final question about the anointed
priest is separate.

MODELING: Partition twelve tribes into two sides. The generalization
from seven to larger numbers is monotone. We compare aggregate counts,
holding other conditions fixed. The complementary bloc is a hypothetical
comparison, not a second group of transgressors. No historical population
figures are assumed. The numerical encoding below is our analysis.
-/

namespace Talmud.Horayot
open Catalog

def threshold (tribes people others : Nat) : Prop :=
  7 ≤ tribes ∨ (tribes = 6 ∧ others < people)

def report (transmitter authority : Person) (t p q : Nat) : Prop :=
  transmitter = «rabbi-shimon-b-elazar» ∧ authority = Person.meir ∧ threshold t p q

private theorem reported (t p q : Nat) :
    report «rabbi-shimon-b-elazar» Person.meir t p q ↔ threshold t p q := by
  simp [report]

/-- The reported criterion is exactly lexicographic comparison. -/
theorem priority (t u p q : Nat) (whole : t + u = 12) :
    report «rabbi-shimon-b-elazar» Person.meir t p q ↔
      u < t ∨ (t = u ∧ q < p) := by
  rw [reported]
  unfold threshold
  omega

theorem never_both (t u p q : Nat) (whole : t + u = 12) :
    ¬ (report «rabbi-shimon-b-elazar» Person.meir t p q ∧
       report «rabbi-shimon-b-elazar» Person.meir u q p) := by
  rw [priority t u p q whole, priority u t q p (by omega)]
  omega

theorem neither_iff (t u p q : Nat) (whole : t + u = 12) :
    (¬ report «rabbi-shimon-b-elazar» Person.meir t p q ∧
     ¬ report «rabbi-shimon-b-elazar» Person.meir u q p) ↔ t = 6 ∧ p = q := by
  simp only [reported, threshold]
  omega

theorem decisive_six (p q : Nat) :
    report «rabbi-shimon-b-elazar» Person.meir 6 p q ↔
      Talmud.Courts.winning (p+q) ≤ p := by
  rw [reported, (Courts.least_majority (p+q) p).2]
  unfold threshold
  omega

/-- SOURCE: the two half cases of the baraita cited by Rabbi Yose
son of Rabbi Abun (Jerusalem 1:7:2). Only the two boundaries are quoted. -/
def boundary (speaker : Person) (t p q : Nat) : Prop :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧
    ((t = 6 ∧ q < p) ∨ (p = q ∧ 6 < t))

theorem boundary_agreement (t p q : Nat) (edge : t = 6 ∨ p = q) :
    boundary «rebbi-yose-b-rebbu-abun» t p q ↔
    report «rabbi-shimon-b-elazar» Person.meir t p q := by
  simp [boundary, reported, threshold]
  omega

theorem population_alone_fails (p q : Nat) (majority : q < p) :
    ¬ report «rabbi-shimon-b-elazar» Person.meir 5 p q ∧
    report «rabbi-shimon-b-elazar» Person.meir 6 p q ∧
    report «rabbi-shimon-b-elazar» Person.meir 7 q p := by
  simp [reported, threshold, majority]

/-- No fixed nonnegative integer weights can encode this rule for every
population. Each tribe on either side in our witnesses can have at least
one member. The two sides are required to be nonempty. -/
theorem no_fixed_weights (a b : Nat) :
    ¬ ∀ t u p q : Nat, t + u = 12 → 0 < t → 0 < u → t ≤ p → u ≤ q →
      (report «rabbi-shimon-b-elazar» Person.meir t p q ↔
        u*a + q*b < t*a + p*b) := by
  intro fits
  have positive := (fits 6 6 7 6 rfl (by decide) (by decide) (by decide) (by decide)).mp
    (by simp [reported, threshold])
  have hb : 1 ≤ b := by omega
  have wrong := (fits 7 5 7 (7+2*a) rfl (by decide) (by decide) (by decide) (by omega)).mp
    (by simp [reported, threshold])
  have lower := Nat.mul_le_mul_left (2*a) hb
  rw [Nat.add_mul] at wrong
  rw [Nat.mul_one] at lower
  omega

/-- For a given population a tribe can be given weight total+1. -/
theorem varying_weight (t u p q : Nat) (whole : t + u = 12) :
    report «rabbi-shimon-b-elazar» Person.meir t p q ↔
      u*(p+q+1) + q < t*(p+q+1) + p := by
  rw [priority t u p q whole]
  rcases Nat.lt_trichotomy u t with h|h|h
  · have step := Nat.mul_le_mul_right (p+q+1) (show u+1 ≤ t by omega)
    rw [Nat.add_mul, Nat.one_mul] at step
    omega
  · subst u; simp
  · have step := Nat.mul_le_mul_right (p+q+1) (show t+1 ≤ u by omega)
    rw [Nat.add_mul, Nat.one_mul] at step
    omega

/-! ## Whose obligation?

SOURCE: 4b:19–5a:3, 5a:5–7, Jerusalem Horayot 1:6:1–2, 1:7:1,
1:8:1–2. Separate the allocation *after* a qualifying High Court error
from the test that qualifies a case. Do not apply the preceding
transmission in Rabbi Meir's name to all the other positions.

MODELING: For seven through twelve participating tribes count one unit
per liable party. Each unit is a bull in the ordinary case or a bull
and a goat in the idolatry case. The formula between the seven and
twelve examples extends the stated per-tribe rules.
-/
structure Shares where
  court : Nat
  active : Nat
  other : Nat
  deriving DecidableEq

def Shares.total (x : Shares) := x.court + x.active + x.other

def assigns (speaker : Person) (t : Nat) (x : Shares) : Prop :=
  (speaker = Person.meir ∧ x = ⟨1,0,0⟩) ∨
  (speaker = Person.yehuda ∧ x = ⟨0,t,12-t⟩) ∨
  (speaker = «shimon-bar-yochai» ∧ x = ⟨1,t,0⟩)

private theorem allocation (t : Nat) (a b c : Shares) :
    (assigns Person.meir t a ∧ assigns Person.yehuda t b ∧
      assigns «shimon-bar-yochai» t c) ↔
      a = ⟨1,0,0⟩ ∧ b = ⟨0,t,12-t⟩ ∧ c = ⟨1,t,0⟩ := by
  simp [assigns, Person.meir, Person.yehuda, «shimon-bar-yochai»]

theorem totals (t : Nat) (lo : 7 ≤ t) (hi : t ≤ 12) (a b c : Shares)
    (m : assigns Person.meir t a) (y : assigns Person.yehuda t b)
    (s : assigns «shimon-bar-yochai» t c) :
    a.total = 1 ∧ b.total = 12 ∧ c.total = t+1 ∧ a.total < c.total := by
  obtain ⟨rfl,rfl,rfl⟩ := (allocation ..).mp ⟨m,y,s⟩
  simp [Shares.total]
  omega

theorem coincident_totals (t : Nat) (lo : 7 ≤ t) (hi : t ≤ 12) (b c : Shares)
    (y : assigns Person.yehuda t b) (s : assigns «shimon-bar-yochai» t c) :
    (b.total = c.total ↔ t = 11) ∧ b ≠ c := by
  simp [assigns, Person.yehuda, Person.meir, «shimon-bar-yochai»] at y s
  subst b c
  simp [Shares.total]
  omega

theorem seven_breakdown (a b c : Shares)
    (m : assigns Person.meir 7 a) (y : assigns Person.yehuda 7 b)
    (s : assigns «shimon-bar-yochai» 7 c) :
    a.total = 1 ∧ b.total = 12 ∧ b.other = 5 ∧ c.total = 8 ∧ c.court = 1 := by
  obtain ⟨rfl,rfl,rfl⟩ := (allocation ..).mp ⟨m,y,s⟩
  decide

/-- SOURCE: Jerusalem 1:8:1. A tribal court acting for its own tribe
is a separate case. The Sages impose no collective obligation here. -/
def localShares (speaker : Option Person) (x : Shares) : Prop :=
  (speaker = some Person.yehuda ∧ x = ⟨0,1,0⟩) ∨
  (speaker = none ∧ x = ⟨0,0,0⟩)

theorem local_difference (a b : Shares)
    (y : localShares (some Person.yehuda) a) (sages : localShares none b) :
    a.total = b.total+1 ∧ a.court = b.court ∧ a.other = b.other := by
  simp [localShares] at y sages
  subst a b
  decide

end Talmud.Horayot
