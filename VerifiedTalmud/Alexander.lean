import VerifiedTalmud.Catalog

namespace Talmud.Alexander
open Catalog

/- SOURCE: Tamid 31b:15 identifies Alexander of Macedon as questioner.
32a:1 gives the elders' answer. The Sages' separate reply on 32a:2
invokes the two similes of Psalm 103:11–12.
MODELING: use positive integer ranks for comparison only. Nothing here
measures astronomical distances or proposes a physical experiment. -/

inductive Voice where | elders | sages
  deriving DecidableEq
open Voice

def answer (asker : Person) (voice : Voice) (height breadth : Nat) : Prop :=
  asker = alexander ∧ 0 < height ∧ 0 < breadth ∧
  match voice with
  | elders => height < breadth
  | sages => height = breadth

inductive Image where | heaven | eastWest
  deriving DecidableEq
open Image

/-- If one magnitude strictly dominates, both similes should use it. -/
def rhetoricalRule (height breadth : Nat) (first second : Image) : Prop :=
  (breadth < height → first = heaven ∧ second = heaven) ∧
  (height < breadth → first = eastWest ∧ second = eastWest)

theorem distinct_images (h b : Nat) (hp : 0 < h) (bp : 0 < b)
    (x y : Image) (ne : x ≠ y) :
    rhetoricalRule h b x y ↔ answer alexander sages h b := by
  constructor
  · rintro ⟨more, less⟩
    refine ⟨rfl, hp, bp, ?_⟩
    change h = b
    have nh : ¬ b < h := fun p => ne ((more p).1.trans (more p).2.symm)
    have nb : ¬ h < b := fun p => ne ((less p).1.trans (less p).2.symm)
    omega
  · rintro ⟨_, _, _, eq⟩
    change h = b at eq
    exact ⟨fun p => by omega, fun p => by omega⟩

theorem psalm_argument (h b : Nat) (hp : 0 < h) (bp : 0 < b) :
    rhetoricalRule h b heaven eastWest ↔ answer alexander sages h b :=
  distinct_images h b hp bp _ _ (by decide)

theorem single_image_insufficient (h b : Nat) (a : answer alexander elders h b) :
    rhetoricalRule h b eastWest eastWest ∧ ¬ rhetoricalRule h b heaven eastWest := by
  have p : h < b := a.2.2.2
  exact ⟨⟨fun q => by omega, fun _ => ⟨rfl, rfl⟩⟩, fun z => by
    have e := (z.2 p).1
    contradiction⟩

/- SOURCE: The response pattern is "all" at either end and "not all"
in the middle. The Sages offer screening as another explanation.
MODELING: a deliberately simple logical alternative. Let a positive
response arise from a rank clearing a cutoff OR from screening. Use
the same rank and screen flag at both ends, and no screen in the middle.
No claim that the passage gives a quantitative or scientific law. -/
def response (rank cutoff : Nat) (screen : Bool) : Prop :=
  cutoff ≤ rank ∨ screen = true

def pattern (asker : Person) (h b cutoff : Nat) (screen : Bool) : Prop :=
  asker = alexander ∧ 0 < h ∧ 0 < b ∧
  response b cutoff screen ∧ ¬ response h cutoff false

theorem no_screen (h b : Nat) :
    (∃ k, pattern alexander h b k false) ↔ answer alexander elders h b := by
  constructor
  · rintro ⟨k, a⟩
    simp [pattern, response] at a
    exact ⟨rfl, a.1, a.2.1, Nat.lt_of_lt_of_le a.2.2.2 a.2.2.1⟩
  · rintro ⟨_, hp, bp, lt⟩
    change h < b at lt
    exact ⟨b, rfl, hp, bp, .inl (by omega), by simp [response, lt]⟩

theorem screening_possible (h b : Nat) (hp : 0 < h) (bp : 0 < b) :
    pattern alexander h b (h + 1) true := by
  simp [pattern, response, hp, bp]

theorem equal_case (h b k : Nat) (s : Bool) (a : answer alexander sages h b) :
    pattern alexander h b k s ↔ s = true ∧ h < k := by
  obtain ⟨_, hp, bp, eq⟩ := a
  change h = b at eq
  subst b
  simp [pattern, response, hp]
  grind

theorem competing_explanations (h : Nat) (hp : 0 < h) :
    (answer alexander elders h (h+1) ∧ pattern alexander h (h+1) (h+1) false) ∧
    (answer alexander sages h h ∧ pattern alexander h h (h+1) true) := by
  simp [answer, pattern, response, hp]

/- SOURCE: 32a:3–6. Heaven first is the elders' answer. Darkness
first is the Gemara's proposed reply from Genesis 1:2–3. The elders
say the second question admits no solution. The Gemara explains why
they decline to specify an order once the subject recurs.
MODELING: abstract just the two creation questions and their sequence. -/
inductive Topic where | heavenEarth | lightDark
  deriving DecidableEq
open Topic
inductive Item where | sky | earth | light | darkness
  deriving DecidableEq
open Item

def verseOrder : Topic → Item × Item
  | heavenEarth => (sky, earth)
  | lightDark => (darkness, light)

def stated (asker : Person) (q : Topic) : Option Item :=
  if asker = alexander ∧ q = heavenEarth then some sky else none

theorem candidate_gap (q : Topic) :
    stated alexander q ≠ some (verseOrder q).1 ↔ q = lightDark := by
  cases q <;> decide

theorem second_reply :
    (verseOrder lightDark).1 = darkness ∧ stated alexander lightDark = none ∧
    stated alexander heavenEarth = some (verseOrder heavenEarth).1 := by decide

/-- Eligibility to supply a candidate based only on question count.
Index zero is the first creation question, excluding the distance question. -/
def predicted (limit previous : Nat) (q : Topic) : Option Item :=
  if previous < limit then some (verseOrder q).1 else none

theorem fitting_limit (limit : Nat) :
    predicted limit 0 heavenEarth = stated alexander heavenEarth ∧
    predicted limit 1 lightDark = stated alexander lightDark ↔ limit = 1 := by
  simp [predicted, stated, verseOrder]
  omega

theorem uniform_choice_impossible (supply : Bool) :
    ¬ ∀ q, stated alexander q =
      (if supply then some (verseOrder q).1 else none) := by
  intro h
  cases supply
  · have := h heavenEarth
    contradiction
  · have := h lightDark
    contradiction

end Talmud.Alexander
