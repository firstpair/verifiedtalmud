import VerifiedTalmud.Catalog

namespace Talmud.GraftTiming
open Catalog

/- SOURCE: Jerusalem Orlah 1:2:8. The two readings of the earlier
planting date, the challenge from the eve of the Sabbatical, the
answer about union, and Joshua of Ono's narrower text.
MODELING: Units for elapsed time can be arbitrary. A comparison of
start dates alone does not decide when fruit becomes permissible.
The cited thirty days below are a separate retention test. The variant
is applied only to the final baraita where it is reported. -/

inductive Stock where | carob | willow deriving DecidableEq

-- Carob stands only for the two cited varieties affected by intent.
def elapsed (authority : Person) (s : Stock) (prior since : Nat) :=
  if authority = «rabbi-yochanan-b-napacha» ∨
      (authority = «rabbi-shimon-b-lakish» ∧ s = .carob)
    then prior + since else since

theorem ageDifference (s : Stock) (prior since : Nat) :
    elapsed «rabbi-yochanan-b-napacha» s prior since =
      elapsed «rabbi-shimon-b-lakish» s prior since +
        (if s = .willow then prior else 0) := by
  cases s <;> simp [elapsed, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish», Nat.add_comm]

theorem separatingCutoffs (s : Stock) (prior since threshold : Nat) :
    (threshold ≤ elapsed «rabbi-yochanan-b-napacha» s prior since ∧
     elapsed «rabbi-shimon-b-lakish» s prior since < threshold) ↔
    s = .willow ∧ since < threshold ∧ threshold ≤ prior + since := by
  cases s <;> simp [elapsed, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»] <;> omega

theorem distinguishable (s : Stock) (prior since : Nat) :
    (∃ t, t ≤ elapsed «rabbi-yochanan-b-napacha» s prior since ∧
      elapsed «rabbi-shimon-b-lakish» s prior since < t) ↔ s = .willow ∧ 0 < prior := by
  simp only [separatingCutoffs]
  constructor
  · rintro ⟨t,hw,hl,hu⟩
    exact ⟨hw, by omega⟩
  · rintro ⟨hw,hp⟩
    exact ⟨since+1,hw,by omega,by omega⟩

-- In the received wording the question of keeping the graft turns
-- on the days leading up to New Year, not the rootstock's total age.
def keep (days : Nat) := 30 ≤ days

theorem oldStockLateUnion (t d : Nat) (late : d < 30) :
    ∃ prior, t ≤ elapsed «rabbi-yochanan-b-napacha» .willow prior d ∧
      elapsed «rabbi-shimon-b-lakish» .willow prior d < 30 ∧ ¬ keep d := by
  refine ⟨t, ?_⟩
  simp [elapsed, keep, «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]
  omega

theorem sameAgeOppositeRetention (age : Nat) (old : 30 ≤ age) :
    ∃ p q, elapsed «rabbi-yochanan-b-napacha» .willow p 29 = age ∧
      elapsed «rabbi-yochanan-b-napacha» .willow q 30 = age ∧ ¬ keep 29 ∧ keep 30 := by
  refine ⟨age - 29,age - 30,?_⟩
  simp [elapsed, keep]
  omega

inductive Act where | planting | layering | graft deriving DecidableEq

-- What verdict can one extract from this baraita alone?
def evidence (variant : Option Person) (act : Act) (days : Nat) : Option Bool :=
  if variant = some «rebbi-joshua-from-ono» ∧ act = .graft then none
  else some (decide (30 ≤ days))

theorem textualDifference (a : Act) (d : Nat) :
    evidence (some «rebbi-joshua-from-ono») a d ≠ evidence none a d ↔ a = .graft := by
  cases a <;> simp [evidence]

theorem lostBoundary (a : Act) (earlier later : Nat) (h : 30 ≤ earlier) (k : later < 30) :
    evidence (some «rebbi-joshua-from-ono») a earlier =
      evidence (some «rebbi-joshua-from-ono») a later ↔ a = .graft := by
  have h' : ¬ 30 ≤ later := by omega
  cases a <;> simp [evidence,h,h']

end Talmud.GraftTiming
