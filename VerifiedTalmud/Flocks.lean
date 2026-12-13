import VerifiedTalmud.Catalog

namespace Talmud.Flocks
open Catalog

/- SOURCE: Bekhorot 54b:10–13. Rabba bar Sheila explains the sixteen
mil range of the shepherd. The thirty-two mil case introduces a middle
location. MODELING: positions on one line measured in any positive
integer subdivision of a mil. First test distance alone. -/
def direct (speaker : Person) (u d : Nat) : Prop :=
  speaker = «rabba-bar-sheila» ∧ 0 < u ∧ d ≤ 16*u

def middle (speaker : Person) (u d x : Nat) : Prop :=
  x ≤ d ∧ direct speaker u x ∧ direct speaker u (d-x)

theorem placement (u d x : Nat) (hu : 0 < u) :
    middle «rabba-bar-sheila» u d x ↔ d - 16*u ≤ x ∧ x ≤ 16*u ∧ x ≤ d := by
  simp [middle, direct, hu]
  omega

theorem outer_bound (u d : Nat) (hu : 0 < u) :
    (∃ x, middle «rabba-bar-sheila» u d x) ↔ d ≤ 32*u := by
  constructor
  · rintro ⟨x, h⟩
    have := (placement _ _ _ hu).mp h
    omega
  · intro h
    exact ⟨d - 16*u, (placement _ _ _ hu).mpr (by omega)⟩

theorem unique_middle (u x : Nat) (hu : 0 < u) :
    middle «rabba-bar-sheila» u (32*u) x ↔ x = 16*u := by
  rw [placement _ _ _ hu]
  omega

theorem indirect_only (u d : Nat) (hu : 0 < u) :
    ((∃ x, middle «rabba-bar-sheila» u d x) ∧
      ¬ direct «rabba-bar-sheila» u d) ↔ 16*u < d ∧ d ≤ 32*u := by
  rw [outer_bound _ _ hu]
  simp [direct, hu, and_comm]

/- DISPUTE: 54b:14–15 and 55a:1–2. Take two outlying groups within
range of the middle but beyond direct range of each other. A middle
animal is a potential link to either group, never two actual animals.
MODELING: extend Rav's two ten-animal tests arithmetically. Shmuel's
one-animal test below is confined to the five-on-each-side example
and assumes that neither the shepherd nor his implements are present. -/
def link (speaker : Person) (left right m : Nat) : Prop :=
  (speaker = rav ∧ 0 < m ∧ 10 ≤ left + m ∧ 10 ≤ right + m) ∨
  (speaker = «shmuel-(amora)» ∧ left = 5 ∧ right = 5 ∧ 0 < m)

private theorem different : rav ≠ «shmuel-(amora)» := by decide

theorem middle_requirement (a b m : Nat) (ha : a < 10) (hb : b < 10) :
    link rav a b m ↔ 10 - min a b ≤ m := by
  simp [link, different]
  omega

theorem five_each (m : Nat) :
    (link «shmuel-(amora)» 5 5 m ∧ ¬ link rav 5 5 m) ↔ 1 ≤ m ∧ m ≤ 4 := by
  simp [link, different, Ne.symm different]
  omega

theorem one_in_middle (a b : Nat) (ha : a < 10) (hb : b < 10) :
    link rav a b 1 ↔ a = 9 ∧ b = 9 := by
  rw [middle_requirement _ _ _ ha hb]
  omega

theorem shmuel_reconstruction :
    link «shmuel-(amora)» 5 5 1 ∧ ¬ link rav 5 5 1 ∧
    link rav 9 9 1 ∧ (9 + 1 + 9 : Nat) < 2*10 := by
  unfold link
  decide

/- SOURCE: 55a:3–4. Five at either end. Rav Pappa gives the shepherd
and implements as alternatives. For the dog, keep both possible
readings of Rav Ashi's unresolved question. -/
inductive Presence where | vacant | shepherd | tools | dog
  deriving DecidableEq
open Presence

def extendsCount (interpreter authority : Person) (p : Presence) : Prop :=
  interpreter = «rav-pappa» ∧ authority = «shmuel-(amora)» ∧
    (p = shepherd ∨ p = tools)

def candidate (asker : Person) (retrieval : Bool) (p : Presence) : Prop :=
  asker = «rav-ashi» ∧ (extendsCount «rav-pappa» «shmuel-(amora)» p ∨
    (p = dog ∧ retrieval = true))

theorem shepherd_or_tools (p : Presence) :
    (∀ retrieval, candidate «rav-ashi» retrieval p) ↔
    extendsCount «rav-pappa» «shmuel-(amora)» p := by
  constructor
  · intro h
    have := h false
    simpa [candidate] using this
  · exact fun h _ => ⟨rfl, .inl h⟩

theorem open_question (p : Presence) :
    (candidate «rav-ashi» true p ∧ ¬ candidate «rav-ashi» false p) ↔ p = dog := by
  cases p <;> unfold candidate extendsCount <;> decide

/- DISPUTE: 55a:5–12,15–16. Compare Rabbi Ammi's initial explanation
with Hiyya bar Abba's report of Yohanan. The bridge question concerns
only the stretch under discussion, with all other conditions satisfied.
Keep the later geographical qualification separate from bridge access. -/
def blocks (teacher interpreter : Person) (bridge : Bool) : Prop :=
  teacher = Person.meir ∧
    ((interpreter = «rabbi-ammi» ∧ bridge = false) ∨
      interpreter = «rabbi-chiyya-b-abba»)

def stretch (reporter source : Person) (fromJerichoDown : Bool) : Prop :=
  reporter = «rabbah-bar-bar-chanah» ∧ source = «rabbi-yochanan-b-napacha» ∧
    fromJerichoDown = true

theorem bridge_difference (bridge : Bool) :
    (blocks Person.meir «rabbi-chiyya-b-abba» bridge ∧
      ¬ blocks Person.meir «rabbi-ammi» bridge) ↔ bridge = true := by
  cases bridge <;> unfold blocks <;> decide

theorem restricted_boundary (stretchFlag bridge : Bool) :
    (stretch «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» stretchFlag ∧
      blocks Person.meir «rabbi-chiyya-b-abba» bridge) ↔ stretchFlag = true := by
  cases stretchFlag <;> cases bridge <;> unfold stretch blocks <;> decide

/-- The discussion goes by ordinary usage for a vow, keeping that
question separate from the tithe definition of this stretch. -/
theorem different_scopes (usage : Bool → Prop) (upstream : usage false) :
    ¬ ∀ location, usage location ↔
      stretch «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» location := by
  intro agrees
  have h := (agrees false).mp upstream
  exact Bool.false_ne_true h.2.2

end Talmud.Flocks
