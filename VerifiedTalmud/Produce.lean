import VerifiedTalmud.Catalog

namespace Talmud.Produce
open Catalog

/- SOURCE: Niddah 50a:8–14. Test ordinary classifications of
protected food drawing nourishment from the ground. The later
exception at 51a:18 is modeled separately. -/
structure Crop where
  food : Bool
  protectedCrop : Bool
  fromSoil : Bool
  together : Bool
  stored : Bool

def tithable (c : Crop) := c.food ∧ c.protectedCrop ∧ c.fromSoil
def corner (c : Crop) := tithable c ∧ c.together ∧ c.stored

theorem reverse_gap (c : Crop) :
    tithable c ∧ ¬ corner c ↔ tithable c ∧ (c.together = false ∨ c.stored = false) := by
  unfold corner
  grind

theorem independent_exclusions :
    let fig : Crop := ⟨true, true, true, false, true⟩
    let vegetable : Crop := ⟨true, true, true, true, false⟩
    tithable fig ∧ ¬ corner fig ∧ tithable vegetable ∧ ¬ corner vegetable := by
  unfold corner tithable
  decide

/-- Count designations for separated onion beds, not their sizes. -/
def beds (speaker : Option Person) (n count : Nat) : Prop :=
  0 < n ∧ ((speaker = none ∧ count = 1) ∨
    (speaker = some «rabbi-yose-b-chalafta» ∧ count = n))

theorem beds_dispute (n x y : Nat)
    (h : beds (some «rabbi-yose-b-chalafta») n x) (k : beds none n y) :
    x = y + (n-1) ∧ (x ≠ y ↔ 2 ≤ n) := by
  simp [beds] at h k
  omega

/- SOURCE: 50a:15–50b:1, 51a:10–14. Endives originally for
animals, then designated for human food while still growing.
Hold the independent requirements for food status fixed. -/
def recognized (reporter teacher : Person) (renewed : Bool) :=
  reporter = «rabbah-bar-bar-chanah» ∧ teacher = «rabbi-yochanan-b-napacha» ∧
  renewed = true

def titheReading (speaker teacher : Person) (guarded : Bool) :=
  speaker = rava ∧ teacher = «rabbi-yochanan-b-napacha» ∧ guarded = true

theorem endive_objection (guarded renewed : Bool) :
    (titheReading rava «rabbi-yochanan-b-napacha» guarded ∧
      ¬ recognized «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» renewed) ↔
    guarded = true ∧ renewed = false := by
  cases guarded <;> cases renewed <;> unfold titheReading recognized <;> decide

/-- The courtyard observation concerns only the effect of protection.
Rav Ashi proposes spontaneous growth with default human use. -/
def courtyard (speaker : Person) (spontaneous protectedCrop : Bool) (due : Bool) :=
  ((speaker = rava ∧ spontaneous = false) ∨
   (speaker = «rav-ashi» ∧ spontaneous = true)) ∧ due = protectedCrop

theorem same_observation (guarded due : Bool) :
    courtyard rava false guarded due ↔ courtyard «rav-ashi» true guarded due := by
  cases guarded <;> cases due <;> unfold courtyard <;> decide

theorem different_premises (origin guarded due : Bool) :
    ¬ (courtyard rava origin guarded due ∧ courtyard «rav-ashi» origin guarded due) := by
  cases origin <;> cases guarded <;> cases due <;> unfold courtyard <;> decide

/- SOURCE: 51a:14–19. Rava reads the implication at the level
of kinds. A category is represented by a separate eligibility
predicate with an instance-to-kind map. No automatic transfer
of a category's rule to every particular harvest is assumed. -/
def kindRule {K : Type} (speaker : Person) (peah tithe : K → Prop) :=
  speaker = rava ∧ ∀ k, peah k → tithe k

def exceptionCase {I : Type} (speaker : Person) (peah tithe : I → Prop) (x : I) :=
  speaker = «rav-shimi-b-ashi» ∧ peah x ∧ ¬ tithe x

theorem literal_refuted {I : Type} (p t : I → Prop) (x : I)
    (h : exceptionCase «rav-shimi-b-ashi» p t x) :
    ¬ ∀ y, p y → t y :=
  fun rule => h.2.2 (rule x h.2.1)

theorem class_exception {I K : Type} (kind : I → K) (p t : I → Prop) (P T : K → Prop)
    (x : I) (h : exceptionCase «rav-shimi-b-ashi» p t x)
    (r : kindRule rava P T) (normal : P (kind x)) :
    T (kind x) ∧ ¬ t x ∧ ¬ (∀ i, T (kind i) → t i) := by
  have yes := r.2 _ normal
  exact ⟨yes, h.2.2, fun all => h.2.2 (all x yes)⟩

theorem compatible :
    ∃ (p t : Bool → Prop) (P T : Unit → Prop),
      kindRule rava P T ∧ P () ∧ exceptionCase «rav-shimi-b-ashi» p t false ∧
      p true ∧ t true := by
  exact ⟨fun _ => True, fun b => b = true, fun _ => True, fun _ => True,
    ⟨rfl, fun _ _ => trivial⟩, trivial, ⟨rfl, trivial, by decide⟩, trivial, rfl⟩

/- SOURCE: 50b:8,12–14. The press makes this city case like a
village for the intent question. Model the human and dog examples
only, with everything apart from the disputed intent test held fixed. -/
def press (interpreter : Person) (teacher : Option Person) (human : Bool) :=
  interpreter = «rabbi-zeira-b-hanina» ∧
    ((teacher = none ∧ human = true) ∨ teacher = some «rabbi-yohanan-b-nuri»)

theorem dog_case (human : Bool) :
    (press «rabbi-zeira-b-hanina» (some «rabbi-yohanan-b-nuri») human ∧
     ¬ press «rabbi-zeira-b-hanina» none human) ↔ human = false := by
  cases human <;> unfold press <;> decide

/- SOURCE: 51b:3–5. Compare the spice rulings only. The two
questions in the objection both challenge purchase without food
susceptibility. Neither supplies the reverse implication. -/
def objection (speaker : Person) (buy food : Bool) :=
  speaker = «rabbi-yohanan-b-nuri» ∧ (buy = true → food = true)

def spices (speaker : Person) (buy food : Bool) :=
  (speaker = Person.akiva ∧ buy = true ∧ food = false) ∨
  (speaker = «rabbi-yohanan-b-nuri» ∧ buy = false ∧ food = false)

theorem vote_change (buy food : Bool) :
    (spices Person.akiva buy food ↔ ¬ objection «rabbi-yohanan-b-nuri» buy food) ∧
    (spices «rabbi-yohanan-b-nuri» buy food ↔
      objection «rabbi-yohanan-b-nuri» buy food ∧ food = false) := by
  cases buy <;> cases food <;> unfold spices objection <;> decide

end Talmud.Produce
