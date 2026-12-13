import VerifiedTalmud.Catalog

namespace Talmud.Concession
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Terumot 5:2. The concession about
impure terumah in pure terumah, the effect of a transferred portion,
and successive falls into ordinary produce are distinct questions. -/

inductive School where | shammai | hillel
  deriving DecidableEq

/-- The argument assumes exactly one school adopts the other's ruling.
The value is eligibility for lifting, leaving the disposal procedure open. -/
def permits (yielding school : School) (after : Bool) : Prop :=
  if after then yielding = .shammai else school = .hillel

def agreement (asker : Person) (yielding : School) : Prop :=
  asker = «rebbi-ayvu-b-naggari» ∧
    ∀ s t, permits yielding s true ↔ permits yielding t true

theorem consensus_underdetermines :
    ∃ a b, agreement «rebbi-ayvu-b-naggari» a ∧ agreement «rebbi-ayvu-b-naggari» b ∧
      (∀ s, permits a s true) ∧ (∀ s, ¬ permits b s true) := by
  refine ⟨.shammai,.hillel,?_⟩
  simp [agreement,permits]

/-- SOURCE: Rabbi Jonah in the name of Rabbi Abbai appeals to the
parallel teaching about the stream between two vessels. Assume it
requires a permissive school in this dispute, at its time of teaching. -/
def compatible (reporter teacher : Person) (yielding : School) (after : Bool) : Prop :=
  reporter = «rabbi-yonah» ∧ teacher = «rebbi-abbai» ∧ ∃ s, permits yielding s after

theorem exact_timing (y : School) (a : Bool) :
    compatible «rabbi-yonah» «rebbi-abbai» y a ↔ a = false ∨ y = .shammai := by
  cases a <;> simp [compatible,permits]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨.shammai,h⟩⟩

theorem ambiguous_date (y : School) :
    (∃ a, compatible «rabbi-yonah» «rebbi-abbai» y a) ∧
    ((∀ a, compatible «rabbi-yonah» «rebbi-abbai» y a) ↔ y = .shammai) := by
  simp only [exact_timing]
  exact ⟨⟨false,Or.inl rfl⟩,fun h => (h true).resolve_left (by decide),
    fun h _ => Or.inr h⟩

/-- The post-concession lifting instruction is independent evidence
if Rabbi Eliezer is read as representing the school of Shammai. -/
def instruction (p : Person) (y : School) : Prop :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ permits y .shammai true

theorem independent_support (y : School) :
    instruction «rabbi-eliezer-b-hyrcanus» y ↔
    ∀ a, compatible «rabbi-yonah» «rebbi-abbai» y a := by
  rw [(ambiguous_date y).2]
  simp [instruction,permits]

/-- DISPUTE: how much counts as terumah on a secondary fall?
Use a common subdivision fine enough to express the exact share.
The eligible ordinary amount is an input, not a conclusion about
whether material carried over from the first lot counts. -/
inductive Account where | full (teacher : Person) | proportion

def enough (a : Account) (full share ordinary : Nat) : Prop :=
  match a with
  | .full p => p = «rabbi-eliezer-b-hyrcanus» ∧ 100 * full ≤ ordinary
  | .proportion => 100 * share ≤ ordinary

theorem divergence_band (allPart share n : Nat) (fraction : share ≤ allPart) :
    (¬ (enough (.full «rabbi-eliezer-b-hyrcanus») allPart share n ↔
        enough .proportion allPart share n)) ↔
    100 * share ≤ n ∧ n < 100 * allPart := by
  simp [enough]
  omega

theorem result_can_change (allPart share : Nat) :
    (∃ n, enough .proportion allPart share n ∧
      ¬ enough (.full «rabbi-eliezer-b-hyrcanus») allPart share n) ↔ share < allPart := by
  simp [enough]
  constructor
  · rintro ⟨n,h,k⟩
    omega
  · intro h
    exact ⟨100 * share, Nat.le_refl _, by omega⟩

theorem extra_ordinary (allPart share n : Nat) (fraction : share ≤ allPart)
    (short : n ≤ 100 * share) :
    (∀ added, enough (.full «rabbi-eliezer-b-hyrcanus») allPart share (n + added) ↔
      100 * share - n + 100 * (allPart - share) ≤ added) := by
  intro added
  simp [enough]
  omega

/-- SOURCE: in the ordinary one-seah-into-one-hundred case, a second
fall intervenes. Compare knowledge with actual removal as a cutoff.
Events receive distinct successive indices. -/
inductive Cutoff where | awareness (teacher : Person) | removal

def separate (c : Cutoff) (known lifted second : Nat) : Prop :=
  match c with
  | .awareness p => p = «shimon-bar-yochai» ∧ known < second
  | .removal => lifted < second

theorem intervening_fall (known lifted second : Nat) (order : known ≤ lifted)
    (distinct : second ≠ lifted) :
    (¬ (separate (.awareness «shimon-bar-yochai») known lifted second ↔
      separate .removal known lifted second)) ↔ known < second ∧ second < lifted := by
  simp [separate]
  omega

theorem gap_required (known lifted : Nat) :
    (∃ second, second ≠ lifted ∧
      separate (.awareness «shimon-bar-yochai») known lifted second ∧
      ¬ separate .removal known lifted second) ↔ known + 1 < lifted := by
  simp [separate]
  constructor
  · rintro ⟨n,h,k,f⟩
    omega
  · intro h
    exact ⟨known + 1,by omega,by omega,by omega⟩

end Talmud.Concession
