import VerifiedTalmud.Catalog
/-! Meilah 8b:7–10 and 9a:3–6. Compare the two formulations
of Rav's teaching. Identify the reports by formulation, leaving the
two homonymous Rav Adda profiles unresolved. Only the scope of the
two actions named in the objection is modeled. -/
namespace Talmud.BirdReadings
open Catalog

inductive Text | sprinkled | squeezed deriving DecidableEq
open Text

def version (sage : Person) (t : Text) (required : Prop) :=
  sage = «rav» ∧ (required ↔ t = squeezed)

def huna (via sage : Person) (t : Text) :=
  via = «rav-huna» ∧ sage = «rav» ∧ t = sprinkled

theorem conflict (r : Prop) : ¬ (version «rav» sprinkled r ∧ version «rav» squeezed r) := by
  simp [version] <;> grind

theorem identifies (t : Text) (r : Prop) (h : version «rav» t r) :
    huna «rav-huna» «rav» t ↔ ¬ r := by
  cases t <;> simp [huna,version] at * <;> grind

inductive Act | first | second deriving DecidableEq
-- true = burnt offering, false = sin offering
def applies (speaker : Person) (splitReading burnt : Bool) (a : Act) :=
  speaker = «avuha-di-shmuel» ∧ (a = .first ∨ splitReading = false ∨ burnt = true)

theorem only (b : Bool) (a : Act) :
    (applies «avuha-di-shmuel» false b a ∧ ¬ applies «avuha-di-shmuel» true b a) ↔ b = false ∧ a = .second := by
  cases a <;> cases b <;> simp [applies]

theorem still_both (a : Act) :
    (∃ b, applies «avuha-di-shmuel» true b a) ∧ (∀ b, applies «avuha-di-shmuel» true b .first) :=
  ⟨⟨true, rfl, Or.inr (Or.inr rfl)⟩,fun _ => ⟨rfl,Or.inl rfl⟩⟩

def fits (via sage objector : Person) (splitReading : Bool) :=
  ∃ t, huna via sage t ∧ version sage t (applies objector splitReading false .second)

theorem resolution (b : Bool) : fits «rav-huna» «rav» «avuha-di-shmuel» b ↔ b = true := by
  simp [fits,huna,version,applies]

theorem ambiguity :
    (∀ a, ∃ b, applies «avuha-di-shmuel» true b a) ∧ ¬ ∀ a b, applies «avuha-di-shmuel» true b a := by
  refine ⟨fun a => (still_both a).1,?_⟩
  intro h
  have := h .second false
  simp [applies] at this

def pair (via school : Person) (a b : Prop) :=
  via = «rav-pappa» ∧ school = «rabbi-yishmael-b-elisha» ∧ (a ↔ ¬ b)

theorem two_transmissions (a b : Prop) (h : pair «rav-pappa» «rabbi-yishmael-b-elisha» a b) :
    (version «rav» sprinkled a ∧ version «rav» squeezed b) ∨
    (version «rav» squeezed a ∧ version «rav» sprinkled b) := by
  simp [pair] at h; simp [version] <;> grind

end Talmud.BirdReadings
