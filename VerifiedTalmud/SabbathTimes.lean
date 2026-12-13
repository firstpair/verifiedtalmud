import VerifiedTalmud.Catalog

/-!
# Starting an activity and interrupting a Friday meal

SOURCE: Jerusalem Talmud Shabbat 1:2:1,4,7,10 in the Venice text.
The Mishnah distinguishes an activity already begun when prayer falls
due from a fresh start. Rabbi Zeriqan reports Rabbi Hanina's belt test
for bathing. Rav uses the shoe. We follow the catalog in indexing
unqualified Hanina under Hanina ben Hama. The text has no patronymic.

SOURCE: Jerusalem Talmud Pesachim 10:1:1–2. The Passover Mishnah is
followed by two teachings about Friday. We model the Friday discussion
only. Rabbi Yehuda and Rabbi Yose differ on continuing to eat and on
interrupting for Shabbat. The account of the meal in Acre concerns the
second issue. The Sages' procedure, covering the table and saying Kiddush,
is reported separately in Shmuel's name.

MODELING: Natural numbers order observations. A marker at an observation
has already occurred. Activities remain in progress up to an exclusive
finish. The model prescribes no clock time for Mincha, the onset of
Shabbat, or dark. We test the two Friday questions independently, without
equating the onset of Shabbat with dark. No opinion on a fresh meal,
subsequent blessings or particular foods is inferred. No order of the belt
and shoe actions is assumed. We omit the special story about Torah study.
-/

namespace Talmud.SabbathTimes

def begun (p : Person) (belt shoe t : Nat) : Prop :=
  (p = Catalog.«rabbi-chanina-b-chama» ∧ belt ≤ t) ∨
  (p = Catalog.«rav» ∧ shoe ≤ t)

theorem bath_gap (b s t : Nat) :
    (¬ (begun Catalog.«rabbi-chanina-b-chama» b s t ↔ begun Catalog.«rav» b s t)) ↔
      min b s ≤ t ∧ t < max b s := by
  simp [begun, Catalog.«rabbi-chanina-b-chama», Catalog.«rav»]
  omega

theorem same_observations (b s : Nat) :
    (∀ t, begun Catalog.«rabbi-chanina-b-chama» b s t ↔ begun Catalog.«rav» b s t) ↔
      b = s := by
  simp [begun, Catalog.«rabbi-chanina-b-chama», Catalog.«rav»]
  constructor
  · intro h
    exact Nat.le_antisymm ((h s).mpr (by omega)) ((h b).mp (by omega))
  · rintro rfl t
    rfl

inductive Obligation
  | prayer | shema
  deriving DecidableEq

/-- Only the exemption from interruption for an activity already begun. -/
def continueBath (p : Person) (what : Obligation) (b s t : Nat) : Prop :=
  begun p b s t ∧ what = .prayer

theorem obligation_matters (what : Obligation) (b s t : Nat) :
    (¬ (continueBath Catalog.«rabbi-chanina-b-chama» what b s t ↔
      continueBath Catalog.«rav» what b s t)) ↔
      what = .prayer ∧ min b s ≤ t ∧ t < max b s := by
  cases what <;> simp [continueBath, bath_gap]

/-- Rav's meal illustrates that washing can precede any actual eating. -/
def atTable (p : Person) (wash finish t : Nat) : Prop :=
  p = Catalog.«rav» ∧ wash ≤ t ∧ t < finish

theorem before_food (wash first finish t : Nat) (h : first ≤ finish) :
    (atTable Catalog.«rav» wash finish t ∧ t < first) ↔ wash ≤ t ∧ t < first := by
  simp [atTable]
  omega

/-- Permission to continue tasting at t, for a meal already in progress.
Only times before dark are tested. -/
def tasting (p : Person) (mincha dark finish t : Nat) : Prop :=
  t < dark ∧ t < finish ∧
    (p = Catalog.«rabbi-yose-b-chalafta» ∨ (p = Catalog.«rabbi-yehudah-b-ilai» ∧ t < mincha))

theorem tasting_gap (m d f t : Nat) :
    (tasting Catalog.«rabbi-yose-b-chalafta» m d f t ∧
      ¬ tasting Catalog.«rabbi-yehudah-b-ilai» m d f t) ↔
      m ≤ t ∧ t < min d f := by
  simp [tasting, Catalog.«rabbi-yose-b-chalafta», Catalog.«rabbi-yehudah-b-ilai»]
  omega

theorem some_disagreement (m d f : Nat) :
    (∃ t, tasting Catalog.«rabbi-yose-b-chalafta» m d f t ∧
      ¬ tasting Catalog.«rabbi-yehudah-b-ilai» m d f t) ↔ m < d ∧ m < f := by
  constructor
  · rintro ⟨t,h⟩
    have := (tasting_gap m d f t).mp h
    omega
  · intro h
    exact ⟨m, (tasting_gap m d f m).mpr (by omega)⟩

theorem prayer_not_tasting (wash m d f : Nat) (hw : wash < m) (hd : m < d) (hf : m < f) :
    atTable Catalog.«rav» wash f m ∧
      ¬ tasting Catalog.«rabbi-yehudah-b-ilai» m d f m ∧
      tasting Catalog.«rabbi-yose-b-chalafta» m d f m := by
  have h := (tasting_gap m d f m).mpr (by omega)
  exact ⟨⟨rfl, by omega, hf⟩, h.2, h.1⟩

inductive Action
  | interrupt | continueMeal | coverAndSanctify
  deriving DecidableEq

/-- The last speaker is a transmitter of the Sages' procedure. -/
def response (p : Person) (start onset finish : Nat) : Option Action :=
  if start < onset ∧ onset < finish then
    if p = Catalog.«rabbi-yehudah-b-ilai» then some .interrupt
    else if p = Catalog.«rabbi-yose-b-chalafta» then some .continueMeal
    else if p = Catalog.«shmuel-(amora)» then some .coverAndSanctify
    else none
  else none

theorem interruption_gap (s o f : Nat) :
    response Catalog.«rabbi-yehudah-b-ilai» s o f ≠
      response Catalog.«rabbi-yose-b-chalafta» s o f ↔ s < o ∧ o < f := by
  simp [response, Catalog.«rabbi-yose-b-chalafta», Catalog.«rabbi-yehudah-b-ilai»]
  grind

theorem distinct_procedure (s o f : Nat) (hs : s < o) (hf : o < f) :
    response Catalog.«shmuel-(amora)» s o f = some .coverAndSanctify ∧
    response Catalog.«rabbi-yehudah-b-ilai» s o f = some .interrupt ∧
    response Catalog.«rabbi-yose-b-chalafta» s o f = some .continueMeal := by
  simp [response, hs, hf, Catalog.«rabbi-yose-b-chalafta», Catalog.«rabbi-yehudah-b-ilai»,
    Catalog.«shmuel-(amora)»]

theorem separate_questions (s m d o f : Nat) (hs : s < m) (hm : m < o) (hd : m < d) :
    ((∃ t, tasting Catalog.«rabbi-yose-b-chalafta» m d f t ∧
      ¬ tasting Catalog.«rabbi-yehudah-b-ilai» m d f t) ∧
      response Catalog.«rabbi-yehudah-b-ilai» s o f =
        response Catalog.«rabbi-yose-b-chalafta» s o f) ↔ m < f ∧ f ≤ o := by
  rw [some_disagreement]
  have := interruption_gap s o f
  grind

end Talmud.SabbathTimes
