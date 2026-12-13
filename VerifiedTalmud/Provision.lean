import VerifiedTalmud.Catalog

namespace Talmud.Provision
open Catalog

/- SOURCE and DISPUTE: Jerusalem Talmud Peah 8:5:1–2. The distributor wants
to reserve a share. Yonah treats the exact measure differently from a surplus.
Hizkiyah starts with the exact measure and describes the reduction by half.
MODELING: common integral units fine enough to express the relevant halves.
The relation covers only the described cases. Silence elsewhere is no ruling.
"pool" is the amount put before the group, with no assumption of equal shares. -/
def allocation (speaker : Person) (measure stock reserved pool : Nat) : Prop :=
  stock = reserved + pool ∧
    ((speaker = «rabbi-yonah» ∧
       ((stock > measure ∧ reserved = pool) ∨ (stock = measure ∧ reserved = 0))) ∨
     (speaker = «rabbi-hizkiyah» ∧ stock = measure ∧ reserved = pool))

theorem exact_yonah (m r p : Nat) :
    allocation «rabbi-yonah» m m r p ↔ r = 0 ∧ p = m := by
  have h : «rabbi-yonah» ≠ «rabbi-hizkiyah» := by decide
  simp only [allocation, h] <;> grind

theorem exact_hizkiyah (m r p : Nat) :
    allocation «rabbi-hizkiyah» (2*m) (2*m) r p ↔ r = m ∧ p = m := by
  have h : «rabbi-hizkiyah» ≠ «rabbi-yonah» := by decide
  simp only [allocation, h] <;> grind

theorem gap_at_measure (m : Nat) (hm : 0 < m) :
    allocation «rabbi-yonah» (2*m) (2*m) 0 (2*m) ∧
    allocation «rabbi-hizkiyah» (2*m) (2*m) m m ∧
    ¬ ∃ r p, allocation «rabbi-yonah» (2*m) (2*m) r p ∧
             allocation «rabbi-hizkiyah» (2*m) (2*m) r p := by
  simp only [exact_yonah, exact_hizkiyah]
  grind

theorem surplus_can_reduce_pool (m s : Nat) (hm : m < 2*s) (hs : s < m) :
    allocation «rabbi-yonah» m m 0 m ∧
    allocation «rabbi-yonah» m (2*s) s s ∧ s < m := by
  refine ⟨(exact_yonah ..).mpr ⟨rfl, rfl⟩, ?_, hs⟩
  exact ⟨by omega, Or.inl ⟨rfl, Or.inl ⟨hm, rfl⟩⟩⟩

theorem surplus_example :
    allocation «rabbi-yonah» 4 4 0 4 ∧
    allocation «rabbi-yonah» 4 6 3 3 ∧ (3 : Nat) < 4 :=
  surplus_can_reduce_pool 4 3 (by decide) (by decide)

/- SOURCE: 8:6:1–2. These predicates test only the stated meal and
residence restrictions. Passing a screen does not guarantee payment. -/
def daily (meals : Nat) : Prop := meals < 2
def chest (resident : Bool) (meals : Nat) : Prop := resident = true ∧ meals < 14

theorem chest_only (resident : Bool) (meals : Nat) :
    chest resident meals ∧ ¬ daily meals ↔
    resident = true ∧ 2 ≤ meals ∧ meals < 14 := by
  unfold chest daily
  grind

theorem daily_only (resident : Bool) (meals : Nat) :
    daily meals ∧ ¬ chest resident meals ↔ resident = false ∧ meals < 2 := by
  unfold chest daily
  cases resident <;> simp <;> omega

/- SOURCE: 8:6:1,3. Two collect the chest and three distribute.
Rabbi Huna gives three for the immediate tamhui. Rabbi Helbo reports
a lower bound on providers in the name of Rabbi Abba bar Zavda.
MODELING: the two named roles can be compared numerically without
assuming the rosters coincide or that three people are always sufficient. -/
def immediate (speaker : Person) (size : Nat) : Prop :=
  speaker = «rebbi-huna» ∧ size = 3

def providers (transmitter authority : Person) (size : Nat) : Prop :=
  transmitter = «rabbi-helbo» ∧ authority = «rebbi-abba-b-zavida» ∧ 3 ≤ size

def chestCrew (collect distribute : Nat) : Prop := collect = 2 ∧ distribute = 3

theorem crew_comparison (a b c : Nat) (h : chestCrew a b) (i : immediate «rebbi-huna» c) :
    a + 1 = c ∧ c = b ∧ providers «rabbi-helbo» «rebbi-abba-b-zavida» c ∧
    ¬ providers «rabbi-helbo» «rebbi-abba-b-zavida» a := by
  unfold chestCrew at h
  unfold immediate at i
  simp only [providers]
  grind

theorem provider_shortfall (n k : Nat) :
    providers «rabbi-helbo» «rebbi-abba-b-zavida» (n+k) ↔ 3 - n ≤ k := by
  simp only [providers]
  grind

theorem losing_one (n : Nat) :
    providers «rabbi-helbo» «rebbi-abba-b-zavida» n ∧
    ¬ providers «rabbi-helbo» «rebbi-abba-b-zavida» (n-1) ↔
    immediate «rebbi-huna» n := by
  simp only [providers, immediate]
  grind

/- SOURCE: 8:8:7. Yaakov bar Idi and Yitzhak bar Nahman gave one dinar
to Hama, father of Oshaya, who passed it on. The account names two
providers without specifying a complete roster. No office or institutional
identity across paragraphs is assumed. -/
def transfer (a b : Person) (unit received forwarded : Nat) : Prop :=
  a = «rabbi-yaakov-b-idi» ∧ b = «rabbi-yitzhak-b-nahman» ∧
  0 < unit ∧ received = unit ∧ forwarded = received

theorem no_net_gain (u r f before after : Nat)
    (t : transfer «rabbi-yaakov-b-idi» «rabbi-yitzhak-b-nahman» u r f)
    (ledger : before + r = after + f) :
    before < before + r ∧ after = before := by
  unfold transfer at t
  omega

def namedCount (a b : Person) : Nat := if a = b then 1 else 2

theorem two_named (extra : Nat) :
    providers «rabbi-helbo» «rebbi-abba-b-zavida»
      (namedCount «rabbi-yaakov-b-idi» «rabbi-yitzhak-b-nahman» + extra) ↔
        1 ≤ extra := by
  have h : namedCount «rabbi-yaakov-b-idi» «rabbi-yitzhak-b-nahman» = 2 := by
    unfold namedCount
    decide
  rw [h]
  exact provider_shortfall 2 extra

end Talmud.Provision
