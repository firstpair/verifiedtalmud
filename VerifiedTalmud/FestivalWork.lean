import VerifiedTalmud.Catalog

namespace Talmud.FestivalWork
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Moed Katan 1:1:3. The question is the
restriction on rainwater for a field needing irrigation. Keep the
two periods disjoint, excluding coincident festivals. -/
inductive Period where
  | festival | seventhYear

def rain (reporter : Person) (period : Period) : Prop :=
  reporter = «rebbi-bisna» ∧ period = .seventhYear

def lastWeek (period : Period) (d : Nat) : Prop :=
  0 < d ∧ d ≤ 7 ∧ (period = .festival ∨ period = .seventhYear)

theorem duration_fails :
    ¬ ∃ policy : Nat → Prop, ∀ period d, lastWeek period d →
      (rain «rebbi-bisna» period ↔ policy d) := by
  rintro ⟨policy,h⟩
  have yes := (h .seventhYear 7 (by simp [lastWeek])).mp ⟨rfl,rfl⟩
  have no := (h .festival 7 (by simp [lastWeek])).mpr yes
  simp [rain] at no

/-! SOURCE: 1:3:1–2. Rabbi Abun's report in the name of Samuel.
The named Tanna is left as a position because the catalogue has
two entries for Eliezer ben Jacob. No interpolation by density. -/
inductive Spacing where
  | wide | tenPerSeah | close
  deriving DecidableEq

inductive Position where
  | benJacob | sages
  deriving DecidableEq

def whole (reporter source : Person) (p : Position) (s : Spacing) : Prop :=
  reporter = «rabbi-abun-jerusalem» ∧ source = «shmuel-(amora)» ∧
    (s = .close ∨ (s = .tenPerSeah ∧ p = .sages))

theorem disputed_spacing (s : Spacing) :
    (whole «rabbi-abun-jerusalem» «shmuel-(amora)» .sages s ∧
    ¬ whole «rabbi-abun-jerusalem» «shmuel-(amora)» .benJacob s) ↔
      s = .tenPerSeah := by
  cases s <;> simp [whole]

/-- The analogy concerns drawing from tree to tree where the whole
plot may not be watered. It is an additional argument. -/
theorem channel_by_analogy (channel : Position → Prop)
    (benJacob : channel .benJacob)
    (analogy : ∀ p q, (whole «rabbi-abun-jerusalem» «shmuel-(amora)» p .wide ↔
        whole «rabbi-abun-jerusalem» «shmuel-(amora)» q .wide) →
        channel p → channel q) :
    channel .sages ∧ ¬ whole «rabbi-abun-jerusalem» «shmuel-(amora)» .sages .wide := by
  exact ⟨analogy .benJacob .sages (by simp [whole]) benJacob, by simp [whole]⟩

/-! SOURCE: 1:2:8. Three routes to the same cited authority for the
warning to keep away. Index one named bearer per route. This does
not reconstruct the full order of transmission. -/
def warning (bearer source : Person) : Prop :=
  (bearer = «rebbi-jacob-b-the-daughter-of-jacob» ∨
   bearer = «rabbi-yaakov-b-acha» ∨
   bearer = «rebbi-uziel-b-rebbi-onias-of-barat-hauran») ∧
  source = «rebbi-onias-from-hauran»

theorem distinct_bearers (a b c : Person)
    (first : warning «rebbi-jacob-b-the-daughter-of-jacob» a)
    (second : warning «rabbi-yaakov-b-acha» b)
    (third : warning «rebbi-uziel-b-rebbi-onias-of-barat-hauran» c) :
    a = b ∧ b = c ∧ c = «rebbi-onias-from-hauran» ∧
    [«rebbi-jacob-b-the-daughter-of-jacob», «rabbi-yaakov-b-acha»,
     «rebbi-uziel-b-rebbi-onias-of-barat-hauran»].Nodup := by
  exact ⟨first.2.trans second.2.symm, second.2.trans third.2.symm, third.2, by decide⟩

/-- For a loose stone allow any relocation. Locations label the
sites indicated by a sign, not the physical position of a grave. -/
def reliable (source : Person) (fixed : Prop) (site : Nat) : Prop :=
  source = «rabbi-shmuel-b-nahmani» ∧
    ∀ after : Nat, (fixed → after = site) → after = site

theorem secure_marker (fixed : Prop) (site : Nat) :
    reliable «rabbi-shmuel-b-nahmani» fixed site ↔ fixed := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have := h.2 (site + 1) (fun hf => (no hf).elim)
    omega
  · exact fun hf => ⟨rfl, fun _ h => h hf⟩

/-- A temporary hazard lasts up to, but excluding, the decay time.
Justus asks about the cost of omitting a sign. The answer weighs
that cost against treating the location as unusable indefinitely. -/
def missed (questioner : Person) (decay day : Nat) : Prop :=
  questioner = «rebbi-justus-b-shunem» ∧ day < decay

def obsolete (decay day : Nat) : Prop := decay ≤ day

theorem temporary_or_permanent (decay : Nat) :
    (∃ bound, ∀ day, bound ≤ day → ¬ missed «rebbi-justus-b-shunem» decay day) ∧
    (∀ bound, ∃ day, bound ≤ day ∧ obsolete decay day) := by
  exact ⟨⟨decay, fun _ h risk => Nat.not_lt_of_ge h risk.2⟩,
    fun b => ⟨max b decay, Nat.le_max_left _ _, Nat.le_max_right _ _⟩⟩

theorem no_permanent_choice (decay : Nat) (eventual : 0 < decay) :
    ¬ ∃ mark : Prop, ∀ day,
      (missed «rebbi-justus-b-shunem» decay day → mark) ∧
      (obsolete decay day → ¬ mark) := by
  rintro ⟨mark,h⟩
  exact (h decay).2 (Nat.le_refl _) ((h 0).1 ⟨rfl,eventual⟩)

/-! DISPUTE: 2:1:1–4. Separate the explanations of the two texts
from the choice of how much loss to accept. -/
inductive Witness where
  | mishnah | repeatedBy (p : Person)

inductive State where
  | macerated | berries
  deriving DecidableEq

def phineas (p : Person) (w : Witness) (s : State) : Prop :=
  p = «rebbi-phineas-b-rebbi-zakkai» ∧
    ((w = .mishnah ∧ s = .macerated) ∨
     (w = .repeatedBy «rabbi-chiyya» ∧ s = .berries))

def caesarea (w : Witness) (p : Person) : Prop :=
  (w = .mishnah ∧ p = «rabbi-yehudah-b-ilai») ∨
  (w = .repeatedBy «rabbi-chiyya» ∧ p = «rabbi-yose-b-chalafta»)

theorem shared_state_impossible (s : State) :
    ¬ (phineas «rebbi-phineas-b-rebbi-zakkai» .mishnah s ∧
       phineas «rebbi-phineas-b-rebbi-zakkai» (.repeatedBy «rabbi-chiyya») s) := by
  cases s <;> simp [phineas]

theorem separate_questions (s : State) (w : Witness) (p : Person)
    (state : phineas «rebbi-phineas-b-rebbi-zakkai» w s)
    (view : caesarea w p) :
    (s = .macerated ∧ p = «rabbi-yehudah-b-ilai») ∨
    (w = .repeatedBy «rabbi-chiyya» ∧ s = .berries ∧ p = «rabbi-yose-b-chalafta») := by
  rcases state.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all [caesarea]

/-- MODELING: A positive loss judged minor is allowed by Yehuda
to avoid a larger one. Zero residual loss satisfies either goal.
No numerical definition of 'minor' is inferred from the text. -/
def acceptable (p : Person) (minor : Prop) (lost risk : Nat) : Prop :=
  lost = 0 ∨ (p = «rabbi-yehudah-b-ilai» ∧ minor ∧ lost < risk)

theorem loss_divide (small : Prop) (n r : Nat) :
    (acceptable «rabbi-yehudah-b-ilai» small n r ∧
      ¬ acceptable «rabbi-yose-b-chalafta» small n r) ↔
    small ∧ 0 < n ∧ n < r := by
  simp [acceptable, «rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta»]
  by_cases h : small <;> simp [h] <;> omega

theorem aggregation (a b ar br : Nat) (smallA smallB joint : Prop) :
    (acceptable «rabbi-yose-b-chalafta» joint (a + b) (ar + br) ↔
      acceptable «rabbi-yose-b-chalafta» smallA a ar ∧
      acceptable «rabbi-yose-b-chalafta» smallB b br) ∧
    ¬ (∀ x y u v : Nat, acceptable «rabbi-yehudah-b-ilai» True (x+y) (u+v) →
      acceptable «rabbi-yehudah-b-ilai» True x u ∧
      acceptable «rabbi-yehudah-b-ilai» True y v) := by
  constructor
  · simp [acceptable, «rabbi-yehudah-b-ilai», «rabbi-yose-b-chalafta»]
  · intro h
    have bad := (h 1 0 1 2 (by simp [acceptable])).1
    simp [acceptable] at bad

end Talmud.FestivalWork
