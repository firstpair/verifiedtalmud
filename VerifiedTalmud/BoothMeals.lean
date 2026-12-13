import VerifiedTalmud.Catalog

namespace Talmud.BoothMeals
open Catalog

/- SOURCE: Jerusalem Sukkah 2:7:1–2. Rabbi Eliezer requires
one meal by day and one by night. The Sages fix only the first
night and reject making up that night. Rabbi Yohanan in Rabbi
Yishmael's name derives the first-night obligation from Passover.

MODELING: each slot records whether that slot's requirement was
met on time. A separate flag marks a qualifying later make-up.
Test only the stated repair of the first night. We leave the
questions of quantity, appetite and intention open. -/
structure Meals where
  night : Fin 7 → Prop
  day : Fin 7 → Prop
  replacement : Prop

def remaining (m : Meals) :=
  (∀ i, m.day i) ∧ ∀ i, i ≠ 0 → m.night i

def settled (p : Option Person) (m : Meals) :=
  (p = some Person.eliezer ∧ remaining m ∧ (m.night 0 ∨ m.replacement)) ∨
  (p = none ∧ m.night 0)

def analogy (reporter teacher : Person) (m : Meals) :=
  reporter = «rabbi-yochanan-b-napacha» ∧ teacher = «rabbi-yishmael-b-elisha» ∧ m.night 0

theorem common_success (m : Meals) :
    (settled (some Person.eliezer) m ∧ settled none m) ↔
    (∀ i, m.day i) ∧ (∀ i, m.night i) := by
  simp [settled,remaining]
  grind

theorem sages_only (m : Meals) :
    (settled none m ∧ ¬ settled (some Person.eliezer) m) ↔
      m.night 0 ∧ ¬ remaining m := by
  simp [settled]
  grind

theorem eliezer_only (m : Meals) :
    (settled (some Person.eliezer) m ∧ ¬ settled none m) ↔
      ¬ m.night 0 ∧ remaining m ∧ m.replacement := by
  simp [settled]
  grind

theorem both_directions_possible :
    (∃ m, settled none m ∧ ¬ settled (some Person.eliezer) m) ∧
    (∃ m, settled (some Person.eliezer) m ∧ ¬ settled none m) := by
  constructor
  · refine ⟨⟨fun i => i = 0,fun _ => False,False⟩,(sages_only _).mpr ⟨rfl,?_⟩⟩
    exact fun h => h.1 0
  · exact ⟨⟨fun i => i ≠ 0,fun _ => True,True⟩,
      (eliezer_only _).mpr ⟨fun h => h rfl,⟨fun _ => trivial,fun _ h => h⟩,trivial⟩⟩

theorem no_repair (m : Meals) (h : ¬ m.replacement)
    (a : settled (some Person.eliezer) m) :
    analogy «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha» m := by
  simp [settled,h] at a
  exact ⟨rfl,rfl,a.2⟩

theorem repair_effect (m : Meals) :
    (settled (some Person.eliezer) {m with replacement := True} ∧
      ¬ settled (some Person.eliezer) {m with replacement := False}) ↔
      remaining m ∧ ¬ analogy «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha» m := by
  simp [settled,remaining,analogy]
  grind

/- SOURCE: :3. A person who omitted construction before the
festival and a person rebuilding after collapse both lack a
usable sukkah now. Model just these histories. The penalty
explanation identifies a distinction between them. -/
inductive History where | omitted | collapsed
  deriving DecidableEq
open History

def instruction (p : Person) (h : History) (rebuild : Prop) :=
  (p = Person.eliezer ∧ h = omitted ∧ ¬ rebuild) ∨
  (p = «bar-kappara» ∧ h = collapsed ∧ rebuild)

theorem history_required :
    ¬ ∃ policy : Prop, instruction Person.eliezer omitted policy ∧
      instruction «bar-kappara» collapsed policy := by
  simp [instruction]

theorem history_suffices (policy : History → Prop) :
    (instruction Person.eliezer omitted (policy omitted) ∧
      instruction «bar-kappara» collapsed (policy collapsed)) ↔
    ∀ h, policy h ↔ h = collapsed := by
  simp [instruction]
  constructor
  · rintro ⟨a,b⟩ h
    cases h <;> simp [a,b]
  · intro h
    simp [h]

end Talmud.BoothMeals
