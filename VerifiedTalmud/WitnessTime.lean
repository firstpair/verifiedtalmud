import VerifiedTalmud.Catalog

/-!
# Two witnesses who name different hours

SOURCE: Mishnah Sanhedrin 5:3 and its quotation on Pesachim 11b:12–13.
The second and third hours agree. For the third and fifth hours Rabbi
Meir rejects the testimony and Rabbi Yehuda accepts it. Both reject the
fifth and seventh hours because the sun changes sides. The Bavli here
explicitly names Rabbi Meir for the first view.

DISPUTE: On 11b:14–15 the first report of Abaye reconciles two statements
by their nearest endpoints. The alternative report (11b:16–12a:1) instead
allows a slight error or an hour plus a little. We model only the first.
Rava's objection at 12a:2 asks what happens if questioning discloses
opposite extremes. At 12a:3–4 he allows one witness to err by just under
two or three hours respectively.

MODELING: Use any positive integer u ticks per half hour. The two starts
a ≤ b are elapsed times, not hour numbers. Abaye can use a shared boundary,
so his report intervals include both ends. For Rava the last tick precedes
the next hour. We compare these numerical tests apart from the distinct
solar evidence, then apply it only to the three cited pairs. The comparison
for arbitrary starting times is a mathematical extension. We do not model
actual guilt, all conditions for valid testimony, or the inquiry into
whether witnesses were elsewhere later on 12a.
-/

namespace Talmud.WitnessTime

inductive View
  | meir | yehuda
  deriving DecidableEq, Repr

def View.speaker : View → Person
  | .meir => Person.meir
  | .yehuda => Person.yehuda

inductive Reading
  | nearest | extremes
  deriving DecidableEq, Repr

def Reading.speaker : Reading → Person
  | .nearest => Catalog.«abaye»
  | .extremes => Catalog.«rava»

def tolerance (v : View) (u : Nat) : Nat :=
  match v with
  | .meir => 0
  | .yehuda => u

def strictLimit (v : View) (u : Nat) : Nat :=
  match v with
  | .meir => 4 * u
  | .yehuda => 6 * u

/-- The event at t is within the permitted error of the reported hour. -/
def possible (v : View) (u start t : Nat) : Prop :=
  start ≤ t + tolerance v u ∧ t ≤ start + 2 * u + tolerance v u

/-- Abaye's first reading seeks one time compatible with both reports. -/
def overlap (v : View) (u a b : Nat) : Prop :=
  ∃ t, possible v u a t ∧ possible v u b t

/-- Rava's test gives one witness the full error, whichever is mistaken. -/
def allPairs (v : View) (u a b : Nat) : Prop :=
  ∀ x y, a ≤ x → x < a + 2 * u → b ≤ y → y < b + 2 * u →
    x < y + strictLimit v u ∧ y < x + strictLimit v u

theorem overlap_iff (v : View) (u a b : Nat) (order : a ≤ b) :
    overlap v u a b ↔ b ≤ a + 2 * u + 2 * tolerance v u := by
  constructor
  · rintro ⟨t, ha, hb⟩
    unfold possible at *
    omega
  · intro h
    refine ⟨a + 2 * u + tolerance v u, ?_⟩
    unfold possible
    omega

/-- Testing the extreme pair suffices. The endpoint b + 2u is excluded. -/
theorem all_pairs_iff (v : View) (u a b : Nat) (hu : 0 < u) (order : a ≤ b) :
    allPairs v u a b ↔ b + 2 * u ≤ a + strictLimit v u := by
  constructor
  · intro h
    have := h a (b + 2*u - 1) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro h x y hxa hxb hya hyb
    omega

def numerical : Reading → View → Nat → Nat → Nat → Prop
  | .nearest => overlap
  | .extremes => allPairs

/-- Different quantifiers and allowances produce the same gap threshold. -/
theorem readings_agree (r s : Reading) (hr : r.speaker = Catalog.«abaye»)
    (hs : s.speaker = Catalog.«rava») (v : View) (u a b : Nat)
    (hu : 0 < u) (order : a ≤ b) :
    numerical r v u a b ↔ numerical s v u a b := by
  cases r <;> cases s <;> first | contradiction | skip
  change overlap v u a b ↔ allPairs v u a b
  rw [overlap_iff v u a b order, all_pairs_iff v u a b hu order]
  cases v <;> simp only [tolerance, strictLimit] <;> omega

/-- The end of hour two and the beginning of hour three coincide. -/
theorem shared_boundary (v : View) (hv : v.speaker = Person.meir) (u t : Nat) :
    (possible v u (2*u) t ∧ possible v u (4*u) t) ↔ t = 4*u := by
  cases v
  · simp only [possible, tolerance]
    omega
  · contradiction

/-- Only the midpoint of the fourth hour reconciles these two reports. -/
theorem unique_midpoint (v : View) (hv : v.speaker = Person.yehuda) (u t : Nat) :
    (possible v u (4*u) t ∧ possible v u (8*u) t) ↔ t = 7*u := by
  cases v
  · contradiction
  · simp only [possible, tolerance]
    omega

/-- If each witness pins down an instant, the first reading's half-hour
allowance no longer suffices at the extremes of hours three and five. -/
theorem extremes_objection (u : Nat) (hu : 0 < u) :
    overlap .yehuda u (4*u) (8*u) ∧
    ¬ ∃ t : Nat, t ≤ 4*u + u ∧ 10*u - 1 ≤ t + u := by
  rw [overlap_iff .yehuda u (4*u) (8*u) (by omega)]
  simp only [tolerance]
  omega

inductive ExamplePair
  | secondThird | thirdFifth | fifthSeventh
  deriving DecidableEq, Repr

def starts (u : Nat) : ExamplePair → Nat × Nat
  | .secondThird => (2*u, 4*u)
  | .thirdFifth => (4*u, 8*u)
  | .fifthSeventh => (8*u, 12*u)

/-- SOURCE: the fifth and seventh hours put the sun in opposite skies. -/
def compatible (r : Reading) (v : View) (u : Nat) (p : ExamplePair) : Prop :=
  p ≠ .fifthSeventh ∧ numerical r v u (starts u p).1 (starts u p).2

theorem cited_cases (r : Reading) (v : View) (u : Nat) (hu : 0 < u) (p : ExamplePair) :
    compatible r v u p ↔
      p = .secondThird ∨ (p = .thirdFifth ∧ v.speaker = Person.yehuda) := by
  have ord : (starts u p).1 ≤ (starts u p).2 := by
    cases p <;> simp only [starts] <;> omega
  have test : numerical r v u (starts u p).1 (starts u p).2 ↔
      overlap v u (starts u p).1 (starts u p).2 := by
    cases r
    · rfl
    · exact (readings_agree .nearest .extremes rfl rfl v u _ _ hu ord).symm
  unfold compatible
  rw [test, overlap_iff v u _ _ ord]
  cases v <;> cases p <;> simp [starts, tolerance, View.speaker, Person.meir, Person.yehuda] <;> omega

/-- A numerical bound alone overgenerates even among the cited pairs. -/
theorem solar_exception (r : Reading) (u : Nat) (hu : 0 < u) :
    numerical r .yehuda u (8*u) (12*u) ∧ ¬ compatible r .yehuda u .fifthSeventh := by
  constructor
  · cases r
    · exact (overlap_iff .yehuda u (8*u) (12*u) (by omega)).mpr (by simp [tolerance]; omega)
    · exact (all_pairs_iff .yehuda u (8*u) (12*u) hu (by omega)).mpr (by simp [strictLimit]; omega)
  · exact fun h => h.1 rfl

end Talmud.WitnessTime
