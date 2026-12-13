import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Bikkurim 1:6–9

Separate bringing fruit from making the declaration. Each section tests
one issue while assuming the other requirements are satisfied. Cases
from distinct rulings are not silently combined into a single code.
-/

namespace Talmud.FirstFruits
open Catalog

inductive Result
  | neither | bringOnly | bringAndRead
  deriving DecidableEq

def brings (outcome : Result) : Prop := outcome ≠ .neither

/-! ## Purchasing trees, 1:6:1–2 and 1:9:1 -/

inductive Purchase
  | oneTree | twoTrees | threeTrees | treeAndGround
  deriving DecidableEq

/-- SOURCE: the first three are sales of trees on another person's
property. The fourth expressly includes the ground. The single-tree
case without land comes from Rabbi Yose ben Hanina's question.
Restrict Rabbi Meir's modification to his explicit two-tree exception. -/
def trees (p : Option Person) : Purchase → Result
  | .oneTree => .neither
  | .twoTrees => if p = some «rabbi-meir» then .bringAndRead else .bringOnly
  | .threeTrees | .treeAndGround => .bringAndRead

theorem tree_disagreement (sale : Purchase) :
    (brings (trees (some «rabbi-meir») sale) ↔ brings (trees none sale)) ∧
    (trees (some «rabbi-meir») sale ≠ trees none sale ↔ sale = .twoTrees) := by
  cases sale <;> simp [brings, trees]

/-- MODELING: retain only the two premises about title in the question.
No opinion about title to land under the other purchases is required. -/
def titlePremise (asker : Person) (ownsLand : Purchase → Bool) : Prop :=
  asker = «rabbi-yose-b-chanina» ∧
    ownsLand .oneTree = false ∧ ownsLand .twoTrees = false

theorem title_insufficient (ownsLand : Purchase → Bool)
    (h : titlePremise «rabbi-yose-b-chanina» ownsLand) :
    ¬ ∃ rule : Bool → Prop, ∀ sale, brings (trees none sale) ↔ rule (ownsLand sale) := by
  rintro ⟨rule, fits⟩
  have one := fits .oneTree
  have two := fits .twoTrees
  rw [h.2.1] at one
  rw [h.2.2] at two
  simp [brings, trees] at one two
  exact one two

/-! ## The declaration season, 1:6:1,6 -/

/-- DISPUTE: use dates strictly within the two intervals to avoid
assigning the shared festival endpoint. The named speaker follows
the local index link for Rabbi Yehuda ben Beteira in 1:6:1. -/
inductive Season
  | beforeSukkot | afterSukkot

def seasonal (p : Option Person) : Season → Result
  | .beforeSukkot => .bringAndRead
  | .afterSukkot =>
    if p = some «rabbi-yehudah-b-betera-(i)» then .bringAndRead else .bringOnly

theorem delayed_delivery (season : Season) :
    brings (seasonal none season) ∧
    (seasonal (some «rabbi-yehudah-b-betera-(i)») season ≠ seasonal none season ↔
      season = .afterSukkot) := by
  cases season <;> simp [brings, seasonal]

/-- SOURCE: colleagues reporting Rabbi Yehoshua ben Levi, as qualified
in response to Rabbi Zeira. Restrict to fruit designated before Sukkot
and brought after Sukkot but before Hanukkah. MODELING: intention
to bring late excludes the fruit from the class which originally
required a declaration. Test only compatibility with Zeira's condition. -/
def colleagues (p : Person) (plannedLate : Bool) (outcome : Result) : Prop :=
  p = «rabbi-yehoshua-b-levi» ∧ plannedLate = true ∧ outcome = .bringOnly

def compatible (p : Person) (originallyRequired : Prop) (outcome : Result) : Prop :=
  p = «rav-zera» ∧ (originallyRequired → outcome = .bringAndRead)

theorem late_intent_needed (plannedLate : Bool) :
    compatible «rav-zera» (plannedLate = false) .bringOnly ↔
      colleagues «rabbi-yehoshua-b-levi» plannedLate .bringOnly := by
  cases plannedLate <;> simp [compatible, colleagues]

/-! ## Sale of the field after designation, 1:7:1–2,5 -/

/-- SOURCE: the seller brings without declaring. The buyer's result
depends on whether the kind has already been designated. Rabbi Yehuda
allows the same kind for the new person. MODELING: identify kinds by
numbers and generalize the previous seller's designation to a list.
The sale itself makes the buyer a different person. -/
def buyer (p : Option Person) (prior : List Nat) (kind : Nat) : Result :=
  if p = some «rabbi-yehudah-b-ilai» ∨ kind ∉ prior then .bringAndRead else .neither

theorem same_kind_iff (prior : List Nat) (kind : Nat) :
    (brings (buyer (some «rabbi-yehudah-b-ilai») prior kind) ∧
      ¬ brings (buyer none prior kind)) ↔ kind ∈ prior := by
  by_cases h : kind ∈ prior <;> simp [buyer, brings, h]

def hasChoice (p : Option Person) (prior stock : List Nat) : Prop :=
  ∃ k ∈ stock, buyer p prior k = .bringAndRead

theorem buyer_without_alternative (prior stock : List Nat) :
    (hasChoice (some «rabbi-yehudah-b-ilai») prior stock ∧ ¬ hasChoice none prior stock) ↔
      stock ≠ [] ∧ ∀ k ∈ stock, k ∈ prior := by
  cases stock <;> simp [hasChoice, buyer]

/-- MODELING: extend the one-person rule from a second visit to an
ordered list of otherwise eligible visits in one declaration cycle.
Each entry records a person, even if that person changes fruit kind. -/
def declarations (seen : List Nat) : List Nat → List Nat
  | [] => []
  | person :: visits =>
    if person ∈ seen then declarations seen visits
    else person :: declarations (person :: seen) visits

def follows (p : Person) (visits speakers : List Nat) : Prop :=
  p = «rabbi-yehudah-b-ilai» ∧ speakers = declarations [] visits

private theorem membership (seen visits : List Nat) (person : Nat) :
    person ∈ declarations seen visits ↔ person ∈ visits ∧ person ∉ seen := by
  induction visits generalizing seen with
  | nil => simp [declarations]
  | cons x xs ih =>
    rw [declarations]
    split <;> simp only [List.mem_cons, ih] <;> grind

theorem all_speakers (visits speakers : List Nat)
    (h : follows «rabbi-yehudah-b-ilai» visits speakers) (person : Nat) :
    person ∈ speakers ↔ person ∈ visits := by
  rw [h.2]
  simp [membership]

theorem once_per_person (visits speakers : List Nat)
    (h : follows «rabbi-yehudah-b-ilai» visits speakers) :
    speakers.Nodup := by
  rw [h.2]
  clear h speakers
  suffices all : ∀ seen, (declarations seen visits).Nodup from all []
  induction visits with
  | nil => simp [declarations]
  | cons x xs ih =>
    intro seen
    rw [declarations]
    split
    · exact ih _
    · exact List.nodup_cons.mpr ⟨by simp [membership], ih _⟩

/-! ## Transjordan, 1:8:1,3 -/

/-- DISPUTE: compare the land of milk and honey test to the anonymous
test excluding land taken on one's own initiative. The witness calls
the expositor Rabbi Avin. Leave the catalog identity open. -/
structure Land where
  milkAndHoney : Prop
  takenBySelf : Prop

def qualifies (p : Option Person) (land : Land) : Prop :=
  if p = some «rabbi-yose-hagelili» then land.milkAndHoney else ¬ land.takenBySelf

theorem transjordan_difference (land : Land) (east : ¬ land.milkAndHoney) :
    (qualifies none land ∧ ¬ qualifies (some «rabbi-yose-hagelili») land) ↔
      ¬ land.takenBySelf := by
  simp [qualifies, east]

theorem half_menasseh :
    let allotment : Land := ⟨False, False⟩
    qualifies none allotment ∧ ¬ qualifies (some «rabbi-yose-hagelili») allotment := by
  simp [qualifies]

end Talmud.FirstFruits
