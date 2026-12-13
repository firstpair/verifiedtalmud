import VerifiedTalmud.Catalog

namespace Talmud.EruvFoods
open Catalog

/- SOURCE: Beitzah 16b:2–4. Use any positive number of ticks per
olive bulk. Interpret "one or a hundred" as a shared minimum for a
nonempty group. Distinguish the rejected per-person hypothesis. -/
def sufficient (reporter teacher : Person) (people unit remaining : Nat) :=
  reporter = «rabbi-abba» ∧ teacher = rav ∧ 0 < people ∧ 0 < unit ∧ unit ≤ remaining

theorem disputed_amount (n u r : Nat) (h : 0 < n) (k : 0 < u) :
    (sufficient «rabbi-abba» rav n u r ∧ ¬ n * u ≤ r) ↔
      u ≤ r ∧ r < n * u := by
  simp [sufficient,h,k]

theorem hundred (u : Nat) (h : 0 < u) :
    sufficient «rabbi-abba» rav 100 u u ∧ ¬ 100 * u ≤ u := by
  rw [disputed_amount _ _ _ (by decide) h]
  omega

theorem tolerable_loss (n u start lost : Nat) (h : 0 < n) (k : 0 < u) :
    sufficient «rabbi-abba» rav n u (start - lost) ↔ lost + u ≤ start := by
  simp [sufficient,h,k]
  omega

/- 16b:5–7. Model the public invitation at the moment of placement.
On the suggested reading, advance awareness by the beneficiary
is dispensable. Keep inclusion by the preparer as a separate test. -/
def intent (reporter teacher : Person) (knows : Bool) :=
  reporter = «rav-huna» ∧ teacher = rav ∧ knows = true

def invitation (host reporter teacher : Person) (limit distance : Nat)
    (included : Bool) (_aware : Bool) :=
  host = «rabbi-yaakov-b-idi» ∧ reporter = «rav-nehumi-bar-zekharya» ∧
  teacher = abaye ∧ distance ≤ limit ∧ included = true

theorem awareness (limit d : Nat) (included aware : Bool) :
    (invitation «rabbi-yaakov-b-idi» «rav-nehumi-bar-zekharya» abaye limit d included aware ∧
     ¬ intent «rav-huna» rav aware) ↔
      d ≤ limit ∧ included = true ∧ aware = false := by
  cases aware <;> simp [invitation,intent]

theorem reach (limit d : Nat) (aware : Bool) :
    (invitation «rabbi-yaakov-b-idi» «rav-nehumi-bar-zekharya» abaye limit d true aware ∧
     ¬ invitation «rabbi-yaakov-b-idi» «rav-nehumi-bar-zekharya» abaye limit (d+1) true aware)
    ↔ d = limit := by
  simp [invitation]
  omega

/- 16b:8–13 and 17a:1. Keep the Rav–Shmuel choice of authority
separate from the two attributions of the lenient position. -/
inductive Kind where | courtyard | boundary
  deriving DecidableEq
open Kind

def chosen (judge : Person) (issuer : Option Person) :=
  (judge = rav ∧ issuer = none) ∨ (judge = «shmuel-(amora)» ∧ issuer = some rabi)

def permits (issuer : Option Person) (reversed : Bool) (k : Kind) :=
  k = courtyard ∧ ((issuer = some rabi ∧ reversed = false) ∨
    (issuer = none ∧ reversed = true))

theorem always_split (p q : Option Person) (h : chosen rav p) (g : chosen «shmuel-(amora)» q)
    (flip : Bool) (k : Kind) :
    (¬ (permits p flip k ↔ permits q flip k)) ↔ k = courtyard := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  simp [chosen,ne,Ne.symm ne] at h g
  subst p
  subst q
  cases flip <;> cases k <;> simp [permits]

/-- Rav's criticism alone permits two explanations. The second
requires the possibility of public error after a stringent ruling. -/
def criticism (critic actor followed : Person) (flip risk : Bool) :=
  critic = rav ∧ actor = «rav-tahlifa-bar-avdimi» ∧ chosen followed (some rabi) ∧
  (permits (some rabi) flip courtyard ∨ risk = true)

theorem criticism_limit (risk : Bool) :
    (∀ flip, criticism rav «rav-tahlifa-bar-avdimi» «shmuel-(amora)» flip risk) ↔
      risk = true := by
  constructor
  · intro h
    simpa [permits] using (h true).2.2.2
  · exact fun h _ => ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩,Or.inr h⟩

def conclusion (first second third issuer : Person) (flip : Bool) :=
  first = rava ∧ second = «rav-chisda» ∧ third = «rav-huna» ∧ issuer = rabi ∧
  ¬ permits (some issuer) flip courtyard

theorem explicit_ruling (flip : Bool) :
    conclusion rava «rav-chisda» «rav-huna» rabi flip ↔ flip = true := by
  cases flip <;> simp [conclusion,permits]

theorem both_forbidden (flip : Bool) (h : conclusion rava «rav-chisda» «rav-huna» rabi flip)
    (k : Kind) : ¬ permits (some rabi) flip k := by
  rw [(explicit_ruling _).mp h]
  simp [permits]

/- 17a:6–8. Separate the conditional placement on the first of
two uncertain days from the definite Friday Festival above. -/
inductive Conditional where | cooking | residence
  deriving DecidableEq
open Conditional

def stipulate (reporter teacher : Person) (k : Conditional) :=
  (reporter = «rav-chiya-b-ashi» ∧ teacher = rav) ∨
  (reporter = rava ∧ teacher = rava ∧ k = cooking)

theorem stipulation_gap (k : Conditional) :
    (stipulate «rav-chiya-b-ashi» rav k ∧ ¬ stipulate rava rava k) ↔ k = residence := by
  cases k <;> unfold stipulate <;> decide

end Talmud.EruvFoods
