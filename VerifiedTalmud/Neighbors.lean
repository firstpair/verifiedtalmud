import VerifiedTalmud.Catalog

/-!
# Trees near a city or a cistern

SOURCE: Mishnah Bava Batra 2:7 and 2:11, reproduced in the Bavli at
24b:2 and 25b:11. The Venice Yerushalmi groups these paragraphs with
the following mishnayot at 2:7:1 and 2:10:1 of the local edition
(the latter marked יא). Both witnesses give the same priorities and
remedies. Bava Batra 24b:12–13 asks why doubt affects the cases differently.

DISPUTE: Abba Shaul requires fifty cubits for every barren tree near a
city. We test his view only on a barren tree other than the two special
species. Rabbi Yose allows a tree to stand even if the cistern came first,
each owner acting on his own land. Direct injury is outside this question
(Bava Batra 25b:13).

MODELING: Distances are whole cubits, with equality satisfying the minimum.
We record obligations to remove a tree and to compensate its owner, without
specifying payment timing or amount. For Abba Shaul we keep the city's
priority rules. For Rabbi Yose we keep the undisputed no-removal cases.
The comparisons concern alternative settings for the same tree, not two
simultaneous claims. No conclusion about a governing opinion is assumed.
-/

namespace Talmud.Neighbors

inductive Tree
  | ordinaryFruit | otherBarren | carob | sycamore
  deriving DecidableEq

def Tree.minimum : Tree → Nat
  | .carob | .sycamore => 50
  | _ => 25

inductive Priority
  | treeFirst | siteFirst | unknown
  deriving DecidableEq

inductive Remedy
  | leaveStanding | cutUnpaid | cutPaid
  deriving DecidableEq

inductive Rule
  | city (tree : Tree)
  | barrenCity
  | cistern (tree : Tree)
  | ownLand (tree : Tree)
  deriving DecidableEq

def Rule.speaker : Rule → Option Person
  | .barrenCity => some Catalog.«abba-shaul»
  | .ownLand _ => some Catalog.«rabbi-yose-b-chalafta»
  | _ => none

def Rule.tree : Rule → Tree
  | .barrenCity => .otherBarren
  | .city t | .cistern t | .ownLand t => t

def cityRemedy (p : Priority) : Remedy :=
  if p = .treeFirst then .cutPaid else .cutUnpaid

def outcome (r : Rule) (d : Nat) (p : Priority) : Remedy :=
  match r with
  | .city t => if d < t.minimum then cityRemedy p else .leaveStanding
  | .barrenCity => if d < 50 then cityRemedy p else .leaveStanding
  | .cistern t => if d < t.minimum ∧ p = .siteFirst then .cutPaid else .leaveStanding
  | .ownLand _ => .leaveStanding

theorem shaul_disagreement (r : Rule) (hr : r.speaker = some Catalog.«abba-shaul»)
    (d : Nat) (p : Priority) :
    outcome r d p ≠ outcome (.city r.tree) d p ↔ 25 ≤ d ∧ d < 50 := by
  cases r <;> simp [Rule.speaker, Catalog.«abba-shaul», Catalog.«rabbi-yose-b-chalafta»] at hr
  cases p <;> simp [outcome, Rule.tree, Tree.minimum, cityRemedy] <;>
    grind

theorem shaul_boundaries (r : Rule) (hr : r.speaker = some Catalog.«abba-shaul»)
    (p : Priority) :
    outcome r 25 p ≠ .leaveStanding ∧
    outcome (.city r.tree) 25 p = .leaveStanding ∧
    outcome r 50 p = .leaveStanding ∧
    outcome (.city r.tree) 50 p = .leaveStanding := by
  cases r <;> simp [Rule.speaker, Catalog.«abba-shaul», Catalog.«rabbi-yose-b-chalafta»] at hr
  cases p <;> decide

theorem yose_disagreement (r : Rule) (hr : r.speaker = some Catalog.«rabbi-yose-b-chalafta»)
    (d : Nat) (p : Priority) :
    outcome r d p ≠ outcome (.cistern r.tree) d p ↔
      d < r.tree.minimum ∧ p = .siteFirst := by
  cases r <;> simp [Rule.speaker, Catalog.«abba-shaul», Catalog.«rabbi-yose-b-chalafta»] at hr
  simp [outcome, Rule.tree]
  grind

theorem yose_species (r : Rule) (hr : r.speaker = some Catalog.«rabbi-yose-b-chalafta»)
    (d : Nat) (hlo : 25 ≤ d) (hhi : d < 50) :
    outcome r d .siteFirst ≠ outcome (.cistern r.tree) d .siteFirst ↔
      r.tree = .carob ∨ r.tree = .sycamore := by
  rw [yose_disagreement r hr]
  cases r.tree <;> simp [Tree.minimum, hhi, Nat.not_lt.mpr hlo]

/-- For the same barren tree with either site already present, exactly one
of the two separate debates changes the remedy below fifty cubits. -/
theorem complementary_ranges (a y : Rule)
    (ha : a.speaker = some Catalog.«abba-shaul»)
    (hy : y.speaker = some Catalog.«rabbi-yose-b-chalafta»)
    (same : a.tree = y.tree) (d : Nat) (hd : d < 50) :
    (outcome a d .siteFirst ≠ outcome (.city a.tree) d .siteFirst) ↔
      outcome y d .siteFirst = outcome (.cistern y.tree) d .siteFirst := by
  have hb : a.tree = .otherBarren := by
    cases a <;> simp [Rule.speaker, Catalog.«abba-shaul», Catalog.«rabbi-yose-b-chalafta»] at ha
    rfl
  have hy' := yose_disagreement y hy d .siteFirst
  rw [shaul_disagreement a ha]
  rw [← same, hb] at hy' ⊢
  simp [Tree.minimum] at hy'
  grind

/-- An obligation survives uncertainty exactly when it applies in both
definite cases. This is derived separately for removal and for payment. -/
def survives (r : Rule) (d : Nat) (obligation : Remedy → Prop) : Prop :=
  obligation (outcome r d .unknown) ↔
    obligation (outcome r d .treeFirst) ∧ obligation (outcome r d .siteFirst)

theorem uncertainty (r : Rule) (d : Nat) :
    survives r d (· ≠ .leaveStanding) ∧ survives r d (· = .cutPaid) := by
  cases r <;> simp [survives, outcome, cityRemedy] <;>
    grind

theorem doubt_near_both (t : Tree) (d : Nat) (h : d < t.minimum) :
    outcome (.city t) d .unknown = .cutUnpaid ∧
    outcome (.cistern t) d .unknown = .leaveStanding := by
  simp [outcome, cityRemedy, h]

theorem same_remedy_iff (t : Tree) (d : Nat) (p : Priority) :
    outcome (.city t) d p = outcome (.cistern t) d p ↔ t.minimum ≤ d := by
  cases p <;> simp [outcome, cityRemedy] <;> grind

theorem removal_monotone (r : Rule) (p : Priority) (near far : Nat) (h : near ≤ far)
    (cut : outcome r far p ≠ .leaveStanding) :
    outcome r near p = outcome r far p := by
  cases r <;> simp [outcome] at cut ⊢ <;> grind

end Talmud.Neighbors
