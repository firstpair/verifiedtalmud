import VerifiedTalmud.Catalog

/-! Kiddushin 33a:13–14 and 33b:15–16. MODEL: approach and departure
are separate. A person in view is assumed to have been noticed unless
the very question concerns recognition. Count the four-cubit mark as
within range and the end of the fourth cubit as the release point. -/
namespace Talmud.StandingRange
open Catalog

inductive Office where | scholar | chiefJudge | nasi
  deriving DecidableEq
open Office

def start (authority : Person) (o : Office) (seen : Prop) (distance : Nat) :=
  authority = «rebbi-eudaimon-from-haifa» ∧ seen ∧ (o ≠ scholar ∨ distance ≤ 4)

def finish (authority : Person) (o : Office) (passed : Nat) (seated : Prop) :=
  authority = «rebbi-eudaimon-from-haifa» ∧
    ((o = nasi ∧ seated) ∨ (o ≠ nasi ∧ 4 ≤ passed))

def abayeRule (p : Person) (primary seen : Prop) (d : Nat) :=
  p = «abaye» ∧ seen ∧ (primary ∨ d ≤ 4)

theorem distance_changes (seen : Prop) (d : Nat) :
    (abayeRule «abaye» True seen d ∧ ¬ abayeRule «abaye» False seen d) ↔ seen ∧ 4 < d := by
  simp [abayeRule]
  <;> grind

theorem unseen (p : Prop) (d : Nat) : ¬ abayeRule «abaye» p False d := by
  simp [abayeRule]

theorem teacher_pair (seen : Prop) (d : Nat) :
    (abayeRule «abaye» False seen d ↔ start «rebbi-eudaimon-from-haifa» scholar seen d) ∧
    (abayeRule «abaye» True seen d ↔ start «rebbi-eudaimon-from-haifa» chiefJudge seen d) := by
  simp [abayeRule,start]

theorem same_start (o : Office) :
    (∀ s d, start «rebbi-eudaimon-from-haifa» o s d ↔
      start «rebbi-eudaimon-from-haifa» nasi s d) ↔ o = chiefJudge ∨ o = nasi := by
  constructor
  · intro h
    have e := h True 5
    cases o <;> simp [start] at *
  · rintro (rfl|rfl) <;> simp [start]

theorem same_finish (o : Office) :
    (∀ d s, finish «rebbi-eudaimon-from-haifa» o d s ↔
      finish «rebbi-eudaimon-from-haifa» scholar d s) ↔ o = scholar ∨ o = chiefJudge := by
  constructor
  · intro h
    have e := h 5 False
    cases o <;> simp [finish] at *
  · rintro (rfl|rfl) <;> simp [finish]

theorem intermediate (o : Office) :
    ((∀ s d, start «rebbi-eudaimon-from-haifa» o s d ↔
      start «rebbi-eudaimon-from-haifa» nasi s d) ∧
     (∀ d s, finish «rebbi-eudaimon-from-haifa» o d s ↔
      finish «rebbi-eudaimon-from-haifa» scholar d s)) ↔ o = chiefJudge := by
  rw [same_start,same_finish]
  cases o <;> simp

theorem after_passing (d : Nat) (s : Prop) :
    (finish «rebbi-eudaimon-from-haifa» chiefJudge d s ∧
     ¬ finish «rebbi-eudaimon-from-haifa» nasi d s) ↔ 4 ≤ d ∧ ¬ s := by
  simp [finish]

theorem no_distance_only :
    ¬ ∃ f : Nat → Prop, ∀ d s, f d ↔ finish «rebbi-eudaimon-from-haifa» nasi d s := by
  rintro ⟨f,h⟩
  have e := (h 5 False).mp ((h 5 True).mpr (by simp [finish]))
  simp [finish] at e

-- The verse about Moses illustrates just one of the two anonymous
-- assignments of praise and criticism preserved in the exchange.
def pair (p q : Person) :=
  (p = «rabbi-ammi» ∧ q = «rabbi-yitzhak-nappaha») ∨
  (p = «rabbi-yitzhak-nappaha» ∧ q = «rabbi-ammi»)

theorem unresolved (p : Person) :
    ((∃ critic, pair p critic) ∧ (∃ praiser, pair praiser p)) ↔
    p = «rabbi-ammi» ∨ p = «rabbi-yitzhak-nappaha» := by
  constructor
  · rintro ⟨⟨_,h⟩,_⟩
    exact h.imp And.left And.left
  · rintro (rfl|rfl)
    · exact ⟨⟨_,.inl ⟨rfl,rfl⟩⟩,_,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨⟨_,.inr ⟨rfl,rfl⟩⟩,_,.inl ⟨rfl,rfl⟩⟩

end Talmud.StandingRange
