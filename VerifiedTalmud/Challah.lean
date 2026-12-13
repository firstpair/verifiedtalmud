import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Challah

Three separate questions about combining batches, the effect of an
earlier designation and the size of the priestly portion.
-/

namespace Talmud.Challah
open Catalog

/-! ## Ownership and objection, 4:1:1–2 -/

inductive Owners
  | one | two

inductive Preference
  | unspecified | allowMixing | keepApart

/-- SOURCE: Rabbi Yohanan treats one owner who objects like two,
and two who do not object like one. The number supplies the default.
MODELING: assume compatible grain and adequate physical adhesion.
Exclude conflicting evidence and dough intended for distribution. -/
def combines (p : Person) (owners : Owners) (pref : Preference) : Prop :=
  p = «rabbi-yochanan-b-napacha» ∧
    (pref = .allowMixing ∨ (pref = .unspecified ∧ owners = .one))

/-- SOURCE: five quarter-kav measures in 2:3:1. MODELING: generalize
the two one-kav batches of 4:1:1 to arbitrary amounts in quarters of
the ordinary kav. Ask whether any obligation arises, not how many.
The special local measures mentioned in 2:3:3 are outside the model. -/
def liable (p : Person) (owners : Owners) (pref : Preference) (x y : Nat) : Prop :=
  5 ≤ x ∨ 5 ≤ y ∨ (combines p owners pref ∧ 5 ≤ x + y)

theorem when_ownership_matters (pref : Preference) (x y : Nat) :
    (liable «rabbi-yochanan-b-napacha» .one pref x y ∧
      ¬ liable «rabbi-yochanan-b-napacha» .two pref x y) ↔
    pref = .unspecified ∧ x < 5 ∧ y < 5 ∧ 5 ≤ x + y := by
  cases pref <;> simp [liable, combines] <;> omega

theorem objection_changes_result (owners : Owners) (x y : Nat) :
    (liable «rabbi-yochanan-b-napacha» owners .allowMixing x y ∧
      ¬ liable «rabbi-yochanan-b-napacha» owners .keepApart x y) ↔
    x < 5 ∧ y < 5 ∧ 5 ≤ x + y := by
  simp [liable, combines]
  omega

/-- SOURCE: Rabbi Yonah's example explains why one owner might knead
in two places without objecting to mixing. MODELING: when space is
insufficient, retain the default in the absence of contrary evidence. -/
def separatePlaces (p : Person) (room : Bool) : Preference :=
  if p = «rabbi-yonah» ∧ room = true then .keepApart else .unspecified

theorem room_for_kneading (room : Bool) (x y : Nat) (hx : x < 5) (hy : y < 5) :
    liable «rabbi-yochanan-b-napacha» .one (separatePlaces «rabbi-yonah» room) x y ↔
      room = false ∧ 5 ≤ x + y := by
  cases room <;> simp [separatePlaces, liable, combines] <;> omega

/-! ## Rabbi Akiva and the single kav, 2:2:1,3 and 4:2:1,8–9 -/

/-- DISPUTE: a portion was already taken from each of two one-kav
batches before they were made into one dough. Distinguish acceptance
of the original designation from a renewed obligation after joining. -/
structure Outcome where
  accepted : Prop
  dueAgain : Prop

inductive Opinion
  | akiva | sages

def speaker : Opinion → Option Person
  | .akiva => some «rabbi-akiva»
  | .sages => none

def report : Opinion → Outcome
  | .sages => ⟨False, True⟩
  | .akiva => ⟨True, False⟩

/-- MODELING: three proposed strengths for an earlier designation.
The step in 4:2:8 presumes a practice alone cannot discharge a later
Torah obligation. No general priority rule is inferred here. -/
inductive Strength
  | ineffective | practiceOnly | biblical

def explains (s : Strength) (o : Outcome) : Prop :=
  (o.accepted ↔ s ≠ .ineffective) ∧ (o.dueAgain ↔ s ≠ .biblical)

theorem strength_from_reunion (s : Strength) (r : Opinion)
    (named : speaker r = some «rabbi-akiva») :
    (explains s (report r) ↔ s = .biblical) ∧
    (explains s (report .sages) ↔ s = .ineffective) := by
  cases r
  · cases s <;> simp [explains, report]
  · contradiction

theorem acceptance_alone_insufficient (r : Opinion) (named : speaker r = some «rabbi-akiva») :
    let o := report r
    (o.accepted ↔ Strength.practiceOnly ≠ .ineffective) ∧
    ¬ explains .practiceOnly o ∧ explains .biblical o := by
  cases r
  · simp [report, explains]
  · contradiction

/-- SOURCE: 2:2:3 distinguishes לכתחילה from לשעבר. The recommendation
is limited to the case in which one cannot prepare the dough in purity. -/
inductive Question
  | recommendSmallBatches | recognizeAfterward | requireAgain

/-- Only applied to the named opinion. Leave the anonymous recommendation
separate from the Sages who address recognition in 4:2. -/
def yes (r : Opinion) : Question → Prop
  | .recommendSmallBatches => False
  | .recognizeAfterward => (report r).accepted
  | .requireAgain => (report r).dueAgain

theorem questions_not_interchangeable (r : Opinion) (named : speaker r = some «rabbi-akiva») :
    ¬ ∃ answer : Prop, ∀ q, yes r q ↔ answer := by
  rintro ⟨answer, all⟩
  cases r
  · exact (all .recommendSmallBatches).mpr ((all .recognizeAfterward).mp trivial)
  · contradiction

/-! ## Private and market batches, 2:3:1,5–6 -/

inductive Use
  | household | wedding | market

/-- SOURCE: Rabbi Yehuda and the Sages explain the same two rates
differently. The wedding of one's son falls under the household rate.
MODELING: amounts of dough in common units, gifts in forty-eighths of
one such unit, avoiding rounding. Assume liability and purity. -/
def gift (p : Person) (purpose : Use) (amount : Nat) : Nat :=
  if p = «rabbi-yehudah-b-ilai» then
    match purpose with
    | .household | .wedding => 2 * amount
    | .market => amount
  else 0

theorem market_matches_home (home market : Nat) :
    gift «rabbi-yehudah-b-ilai» .household home ≤
      gift «rabbi-yehudah-b-ilai» .market market ↔
    2 * home ≤ market := by
  simp [gift]

/-- MODELING: the Sages explain why a baker's larger batch can give
a meaningful gift at the smaller rate. Test a hypothetical common
minimum, without attributing a numerical minimum to the passage. -/
theorem sufficient_gift_iff (home market : Nat) :
    (∃ goal : Nat,
      gift «rabbi-yehudah-b-ilai» .market home < goal ∧
      goal ≤ gift «rabbi-yehudah-b-ilai» .household home ∧
      goal ≤ gift «rabbi-yehudah-b-ilai» .market market) ↔
      0 < home ∧ home < market := by
  simp only [gift, ite_true]
  constructor
  · rintro ⟨goal, a, b, c⟩
    omega
  · rintro ⟨a, b⟩
    exact ⟨home + 1, by omega, by omega, by omega⟩

theorem size_alone_insufficient (amount : Nat) (pos : 0 < amount) :
    ¬ ∃ bySize : Nat → Nat, ∀ purpose,
      gift «rabbi-yehudah-b-ilai» purpose amount = bySize amount := by
  rintro ⟨bySize, all⟩
  have eq := (all .wedding).trans (all .market).symm
  simp [gift] at eq
  omega

end Talmud.Challah
