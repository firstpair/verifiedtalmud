import VerifiedTalmud.Lots

/-!
# From textual counts to court sizes (Sanhedrin 2a–3b)

Distinguish a tally of judges, an odd panel, and the number needed to
carry an ordinary majority. The numerical objection at 3b:15 is not a
voting rule for every court. No abstention or expansion of an existing
court is modeled here. The population tests hold all other conditions
fixed. The witnesses agree on the two population figures, but we do not
use the separate explanation in Jerusalem Sanhedrin 1:4:6.
-/
namespace Talmud.Courts
open Catalog

/-- The least odd panel above or at a proposed tally. -/
def oddPanel (tally : Nat) := 2 * (tally / 2) + 1

theorem minimal_odd (t n : Nat) :
    n = oddPanel t ↔ t ≤ n ∧ n % 2 = 1 ∧
      ∀ k, t ≤ k → k % 2 = 1 → n ≤ k := by
  unfold oddPanel
  constructor
  · intro hn
    refine ⟨by omega, by omega, ?_⟩
    intro k hk odd
    omega
  · rintro ⟨ge, odd, least⟩
    have := least (2 * (t / 2) + 1) (by omega) (by omega)
    omega

/-- SOURCE: 3b:2–5,17. For Rabbi Yoshiah the first occurrence in this
passage counts because of the choice of word. Do not generalize this
to all opening terms. Rabbi Yonatan counts two and adds a seat.
Rabbi's final derivation uses two pairs and adds a seat. -/
def derivation (p : Person) (raw seats : Nat) : Prop :=
  (p = «rabbi-yoshiah» ∧ raw = 3 ∧ seats = raw) ∨
  (p = «rabbi-yonatan» ∧ raw = 2 ∧ seats = oddPanel raw) ∨
  (p = rabi ∧ raw = 2 + 2 ∧ seats = oddPanel raw)

theorem same_panel (a b x y : Nat) :
    (derivation «rabbi-yoshiah» a x ∧ derivation «rabbi-yonatan» b y) ↔
    (a = b + 1 ∧ b = 2 ∧ x = y ∧ y = 3) := by
  simp [derivation, «rabbi-yoshiah», «rabbi-yonatan», rabi, oddPanel]
  omega

/-- MODELING: floor(n/2)+1 is the smallest count strictly above half.
In the rejected explanation at 3b:14 the target is this count on an
odd panel. The unique panel is a consequence, not an extra premise. -/
def winning (n : Nat) := n / 2 + 1

theorem least_majority (n votes : Nat) : winning n ≤ votes ↔ n < 2 * votes := by
  unfold winning
  omega

theorem inverse_majority (target n : Nat) :
    (n % 2 = 1 ∧ winning n = target) ↔ n + 1 = 2 * target := by
  unfold winning
  omega

def proposed (speaker : Person) (target size : Nat) : Prop :=
  speaker = rabi ∧ size % 2 = 1 ∧ winning size = target

/-- SOURCE: Rabbi Abbahu transfers the same reasoning to a larger court.
This is the consequence he challenges, not his own proposed panel. -/
def challenge (critic : Person) (original expanded : Nat) : Prop :=
  critic = «rabbi-abahu» ∧ proposed rabi original expanded ∧ original < expanded

theorem challenge_range (original expanded : Nat) :
    challenge «rabbi-abahu» original expanded ↔
    1 < original ∧ expanded + 1 = 2 * original := by
  simp only [challenge, proposed, true_and, inverse_majority]
  omega

theorem impossible_transfer (n : Nat) (h : 1 < n) :
    ¬ proposed rabi n n ∧ ∃ k, challenge «rabbi-abahu» n k ∧ ∀ j, challenge «rabbi-abahu» n j → j = k := by
  refine ⟨?_, 2*n-1, (challenge_range ..).mpr (by omega), ?_⟩
  · simp only [proposed, true_and, inverse_majority]
    omega
  · intro k hk
    rw [challenge_range] at hk
    omega

theorem abahu_panels (great lesser : Nat) :
    (challenge «rabbi-abahu» 71 great ∧ challenge «rabbi-abahu» 23 lesser) ↔
      great = 141 ∧ lesser = 45 := by
  rw [challenge_range, challenge_range]
  omega

theorem five_two_ways (n : Nat) :
    (proposed rabi 3 n ↔ derivation rabi 4 n) ∧ (derivation rabi 4 n ↔ n = 5) := by
  simp only [proposed, true_and, inverse_majority]
  simp [derivation, rabi, «rabbi-yoshiah», «rabbi-yonatan», oddPanel]

/-! ## The two sizes of the Great Sanhedrin

SOURCE: 2a:13 and 17a:1–2. The Sages count Moses in addition to the
seventy elders. Rabbi Yehuda does not count the extra seat. The equation
uses the anonymous Babylonian lottery of 17a:5–6 as an explicit premise.
-/

def greatSeats (teacher : Option Person) (leader : Person) (elders seats : Nat) : Prop :=
  leader = moses ∧
   ((teacher = none ∧ seats = elders + 1) ∨
    (teacher = some Person.yehuda ∧ seats = elders))

theorem after_draw (elders a b : Nat) (h : Lots.bavli moses 72 elders) :
    (greatSeats none moses elders a ∧ greatSeats (some Person.yehuda) moses elders b) ↔
    a = 71 ∧ b = 70 := by
  have he : elders = 70 := (Lots.bavli_total elders).mp h
  simp [greatSeats, he]

theorem same_majority (elders a b : Nat) (h : Lots.bavli moses 72 elders)
    (ha : greatSeats none moses elders a) (hb : greatSeats (some Person.yehuda) moses elders b) :
    winning a = winning b ∧ (∃ k, b = k+k) ∧ ¬ (∃ k, a = k+k) := by
  obtain ⟨rfl,rfl⟩ := (after_draw elders a b h).mp ⟨ha,hb⟩
  exact ⟨rfl, ⟨35,rfl⟩, by rintro ⟨k,hk⟩; omega⟩

/-! ## The lesser court and the city

SOURCE: 2a:14–2b:2 and Jerusalem 1:4:1. Count the two excluded
spies exactly once, two congregations, then two more and round up to
an odd panel. Compare thresholds using complete groups of ten. -/
def congregation (excluded : List Person) (n : Nat) : Prop :=
  excluded.Perm [joshua, caleb] ∧ n + excluded.length = 12

def lesserSeats (n : Nat) := oddPanel (2*n + 2)

theorem lesser_from_spies (ps : List Person) (n : Nat)
    (hp : ps.Perm [joshua, caleb]) :
    congregation ps n ↔ lesserSeats n = 23 := by
  have len : ps.length = 2 := hp.length_eq
  simp [congregation, hp, len, lesserSeats, oddPanel]
  omega

def eligible (speaker : Option Person) (population : Nat) : Prop :=
  match speaker with
  | none => 120 ≤ population
  | some p => p = «rabbi-nehemiyah» ∧ 23 ≤ population / 10

theorem population_gap (p : Nat) :
    (eligible none p ∧ ¬ eligible (some «rabbi-nehemiyah») p) ↔
      120 ≤ p ∧ p < 230 := by
  simp [eligible]
  omega

theorem census_to_panel (n p : Nat) (h : congregation [joshua, caleb] n) :
    eligible (some «rabbi-nehemiyah») p ↔ 10 * lesserSeats n ≤ p := by
  rw [(lesser_from_spies _ n (List.Perm.refl _)).mp h]
  simp [eligible]
  omega

end Talmud.Courts
