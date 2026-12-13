import VerifiedTalmud.Catalog

/-!
# Temple tickets and the evening accounts

SOURCE: Jerusalem Talmud Shekalim 5:1:1 and 5:3:1–2, Venice. Yohanan
ben Phinehas issues tickets and Ahiyya supplies the goods. In the
evening Yohanan personally covers shortages, while the Temple retains
the surplus. A lost ticket must await reconciliation.

DISPUTE: Ben Azzai has a separate ticket for the poor applicant.
The Sages use the ordinary lamb ticket for this case. We follow
Guggenheimer's reading of the difficult wording concerning the extra
log, but model only which ticket is presented.

MODELING: Compare ticket categories, ignoring language. Count one
ticket per request. For the cash model use a common value unit for
collections and the supplies represented by returned tickets. Model
one positive lost claim at evening, with interchangeable stock and
enough unassigned value as the test. Do not infer how multiple claims
would be prioritized. Do not identify Ahiyya with a later namesake.
-/

namespace Talmud.TempleAccounts
open Catalog

inductive Request where
  | cattle | ram | lamb | poor | rich
  deriving DecidableEq

def ordinary : Request → Request
  | .poor => .lamb
  | r => r

def issue (teacher : Person) (r label : Request) : Prop :=
  teacher = «shimon-b-azzai» ∧ label = r

theorem same_ticket (a b : Request) :
    ordinary a = ordinary b ∧ ¬ (∃ t, issue «shimon-b-azzai» a t ∧ issue «shimon-b-azzai» b t) ↔
    (a = .poor ∧ b = .lamb) ∨ (a = .lamb ∧ b = .poor) := by
  cases a <;> cases b <;> simp [ordinary, issue]

def splitCount (teacher : Person) (lamb poor combined : Nat) : Prop :=
  teacher = «shimon-b-azzai» ∧ lamb + poor = combined

theorem split_possible (combined poor : Nat) :
    (∃ lamb, splitCount «shimon-b-azzai» lamb poor combined) ↔ poor ≤ combined := by
  simp only [splitCount]
  constructor
  · rintro ⟨x, h, k⟩
    omega
  · intro h
    exact ⟨combined - poor, trivial, by omega⟩

theorem count_ambiguous (combined : Nat) :
    (∃ x y, splitCount «shimon-b-azzai» x 0 combined ∧
            splitCount «shimon-b-azzai» y 1 combined) ↔ 0 < combined := by
  constructor
  · rintro ⟨x, y, _, h⟩
    exact (split_possible ..).mp ⟨y, h⟩
  · intro h
    exact ⟨combined, combined - 1, ⟨rfl, rfl⟩, rfl, by omega⟩

def settles (officer : Person) (cash redeemed personal surplus : Nat) : Prop :=
  officer = «johanan-b-phineas» ∧ personal = redeemed - cash ∧ surplus = cash - redeemed

theorem conservation (cash goods p s : Nat)
    (h : settles «johanan-b-phineas» cash goods p s) :
    cash + p = goods + s ∧ (p = 0 ∨ s = 0) := by
  unfold settles at h
  omega

theorem unique_settlement (cash goods p s : Nat) :
    settles «johanan-b-phineas» cash goods p s ↔
      cash + p = goods + s ∧ (p = 0 ∨ s = 0) := by
  simp [settles]
  omega

theorem balanced_addition (cash goods p s amount : Nat) :
    settles «johanan-b-phineas» (cash + amount) (goods + amount) p s ↔
    settles «johanan-b-phineas» cash goods p s := by
  simp [settles]
  omega

/-- Compare pooling with settling two blocks independently. -/
theorem pooling (a b c d p s q t u v : Nat)
    (x : settles «johanan-b-phineas» a b p s)
    (y : settles «johanan-b-phineas» c d q t)
    (z : settles «johanan-b-phineas» (a+c) (b+d) u v) :
    p + q = u + min (p + q) (s + t) ∧
    s + t = v + min (p + q) (s + t) := by
  unfold settles at *
  omega

theorem pooling_strict (a b c d p s q t u v : Nat)
    (x : settles «johanan-b-phineas» a b p s)
    (y : settles «johanan-b-phineas» c d q t)
    (z : settles «johanan-b-phineas» (a+c) (b+d) u v) :
    u < p + q ↔ (a < b ∧ d < c) ∨ (b < a ∧ c < d) := by
  unfold settles at *
  omega

def canReplace (cash redeemed claim : Nat) := redeemed + claim ≤ cash

theorem lost_ticket (cash goods p s value : Nat) (hv : 0 < value)
    (h : settles «johanan-b-phineas» cash goods p s) :
    canReplace cash goods value ↔ value ≤ s := by
  unfold settles at h
  unfold canReplace
  omega

theorem replacement_cost (cash goods p s value : Nat)
    (h : settles «johanan-b-phineas» cash goods p s)
    (paid : canReplace cash goods value) :
    p = 0 ∧ settles «johanan-b-phineas» cash (goods + value) 0 (s - value) := by
  unfold canReplace at paid
  unfold settles at h
  simp [settles]
  omega

theorem exact_replacement (cash goods p s value : Nat) (hv : 0 < value)
    (h : settles «johanan-b-phineas» cash goods p s) :
    settles «johanan-b-phineas» cash (goods + value) 0 0 ↔ value = s := by
  unfold settles at h
  simp [settles]
  omega

end Talmud.TempleAccounts
